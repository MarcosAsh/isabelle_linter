//! A prover behind the protocol: a server process that reads requests and writes responses.

use crate::protocol::{Answer, File, Hello, Question, Request, Response};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub type Result<T> = std::result::Result<T, String>;

pub trait Prover {
    fn hello(&mut self) -> Result<Hello>;
    fn load(&mut self, file: &str) -> Result<File>;
    /// All questions go out at once; the server may answer them in any order.
    fn ask(&mut self, questions: &[Question]) -> Result<Vec<Answer>>;
}

pub struct Server {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Server {
    pub fn start(command: &[String]) -> Result<Server> {
        let (program, args) = command.split_first().ok_or("empty server command")?;
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot start {program}: {e}"))?;
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Ok(Server {
            child,
            input,
            output,
        })
    }

    fn send(&mut self, request: &Request) -> Result<()> {
        send(&mut self.input, request)
    }

    fn receive(&mut self) -> Result<Response> {
        receive(&mut self.output)
    }
}

fn send(input: &mut ChildStdin, request: &Request) -> Result<()> {
    let line = serde_json::to_string(request).map_err(|e| e.to_string())?;
    writeln!(input, "{line}")
        .and_then(|_| input.flush())
        .map_err(|e| format!("server gone: {e}"))
}

fn receive(output: &mut BufReader<ChildStdout>) -> Result<Response> {
    let mut line = String::new();
    match output.read_line(&mut line) {
        Ok(0) => Err("server closed its output".to_string()),
        Ok(_) => {
            match serde_json::from_str(&line).map_err(|e| format!("bad response {line:?}: {e}"))? {
                Response::Error { message } => Err(message),
                response => Ok(response),
            }
        }
        Err(e) => Err(format!("server gone: {e}")),
    }
}

fn answers(output: &mut BufReader<ChildStdout>, count: usize) -> Result<Vec<Answer>> {
    let mut answers = Vec::new();
    while answers.len() < count {
        match receive(output)? {
            Response::Answer { answer } => answers.push(answer),
            other => return Err(format!("expected answer, got {other:?}")),
        }
    }
    Ok(answers)
}

impl Prover for Server {
    fn hello(&mut self) -> Result<Hello> {
        self.send(&Request::Hello)?;
        match self.receive()? {
            Response::Hello { hello } => Ok(hello),
            other => Err(format!("expected hello, got {other:?}")),
        }
    }

    fn load(&mut self, file: &str) -> Result<File> {
        self.send(&Request::Load {
            file: file.to_string(),
        })?;
        match self.receive()? {
            Response::Loaded { file } => Ok(file),
            other => Err(format!("expected loaded, got {other:?}")),
        }
    }

    /// Questions go out from their own thread, since a server that answers as it reads stops
    /// reading once its output pipe is full.
    fn ask(&mut self, questions: &[Question]) -> Result<Vec<Answer>> {
        let Server {
            child,
            input,
            output,
        } = self;
        // the side that fails kills the server, so the other one stops waiting
        let child = std::sync::Mutex::new(child);
        let kill = || {
            let _ = child.lock().map(|mut child| child.kill());
        };
        std::thread::scope(|scope| {
            let sending = scope.spawn(|| {
                let sent = questions.iter().try_for_each(|question| {
                    let question = question.clone();
                    send(input, &Request::Ask { question })
                });
                if sent.is_err() {
                    kill();
                }
                sent
            });
            let received = answers(output, questions.len());
            if received.is_err() {
                kill();
            }
            let sent = sending.join().unwrap_or(Err("cannot send".to_string()));
            let received = received?;
            sent.map(|_| received)
        })
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
