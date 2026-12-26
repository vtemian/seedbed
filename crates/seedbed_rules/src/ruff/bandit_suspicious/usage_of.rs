#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::ruff) enum Usage {
    Pickle,
    Marshal,
    InsecureHash,
    InsecureCipher,
    InsecureCipherMode,
    Mktemp,
    Eval,
    MarkSafe,
    UrlOpen,
    Random,
    Telnet,
    CElementTree,
    ElementTree,
    ExpatReader,
    ExpatBuilder,
    Sax,
    MiniDom,
    PullDom,
    Ftp,
    UnverifiedContext,
}

pub(super) fn usage_of(path: &str) -> Option<Usage> {
    let module = path.split('.').next()?;
    match module {
        "Crypto" | "Cryptodome" | "cryptography" => cryptography(path),
        "xml" => xml(path),
        "telnetlib" => Some(Usage::Telnet),
        "ftplib" => Some(Usage::Ftp),
        _ => standard(path),
    }
}

fn standard(path: &str) -> Option<Usage> {
    match path {
        "pickle.load"
        | "pickle.loads"
        | "pickle.Unpickler"
        | "dill.load"
        | "dill.loads"
        | "dill.Unpickler"
        | "shelve.open"
        | "shelve.DbfilenameShelf"
        | "jsonpickle.decode"
        | "jsonpickle.unpickler.decode"
        | "pandas.read_pickle" => Some(Usage::Pickle),
        "marshal.load" | "marshal.loads" => Some(Usage::Marshal),
        "tempfile.mktemp" => Some(Usage::Mktemp),
        ".eval" | "builtins.eval" => Some(Usage::Eval),
        "django.utils.safestring.mark_safe" | "django.utils.html.mark_safe" => {
            Some(Usage::MarkSafe)
        }
        "urllib.request.Request"
        | "urllib.request.urlopen"
        | "urllib.request.urlretrieve"
        | "urllib.request.URLopener"
        | "urllib.request.FancyURLopener"
        | "six.moves.urllib.request.Request"
        | "six.moves.urllib.request.urlopen"
        | "six.moves.urllib.request.urlretrieve"
        | "six.moves.urllib.request.URLopener"
        | "six.moves.urllib.request.FancyURLopener" => Some(Usage::UrlOpen),
        "random.Random" | "random.random" | "random.randrange" | "random.randint"
        | "random.choice" | "random.choices" | "random.uniform" | "random.triangular"
        | "random.randbytes" => Some(Usage::Random),
        "ssl._create_unverified_context" => Some(Usage::UnverifiedContext),
        _ => None,
    }
}

fn cryptography(path: &str) -> Option<Usage> {
    match path {
        "Crypto.Hash.SHA.new"
        | "Crypto.Hash.MD2.new"
        | "Crypto.Hash.MD3.new"
        | "Crypto.Hash.MD4.new"
        | "Crypto.Hash.MD5.new"
        | "Cryptodome.Hash.SHA.new"
        | "Cryptodome.Hash.MD2.new"
        | "Cryptodome.Hash.MD3.new"
        | "Cryptodome.Hash.MD4.new"
        | "Cryptodome.Hash.MD5.new"
        | "cryptography.hazmat.primitives.hashes.SHA1"
        | "cryptography.hazmat.primitives.hashes.MD5" => Some(Usage::InsecureHash),
        "Crypto.Cipher.ARC2.new"
        | "Crypto.Cipher.Blowfish.new"
        | "Crypto.Cipher.DES.new"
        | "Crypto.Cipher.XOR.new"
        | "Cryptodome.Cipher.ARC2.new"
        | "Cryptodome.Cipher.Blowfish.new"
        | "Cryptodome.Cipher.DES.new"
        | "Cryptodome.Cipher.XOR.new"
        | "cryptography.hazmat.primitives.ciphers.algorithms.ARC4"
        | "cryptography.hazmat.primitives.ciphers.algorithms.Blowfish"
        | "cryptography.hazmat.primitives.ciphers.algorithms.IDEA" => Some(Usage::InsecureCipher),
        "cryptography.hazmat.primitives.ciphers.modes.ECB" => Some(Usage::InsecureCipherMode),
        _ => None,
    }
}

fn xml(path: &str) -> Option<Usage> {
    match path {
        "xml.etree.cElementTree.parse"
        | "xml.etree.cElementTree.iterparse"
        | "xml.etree.cElementTree.fromstring"
        | "xml.etree.cElementTree.XMLParser" => Some(Usage::CElementTree),
        "xml.etree.ElementTree.parse"
        | "xml.etree.ElementTree.iterparse"
        | "xml.etree.ElementTree.fromstring"
        | "xml.etree.ElementTree.XMLParser" => Some(Usage::ElementTree),
        "xml.sax.expatreader.create_parser" => Some(Usage::ExpatReader),
        "xml.dom.expatbuilder.parse" | "xml.dom.expatbuilder.parseString" => {
            Some(Usage::ExpatBuilder)
        }
        "xml.sax.parse" | "xml.sax.parseString" | "xml.sax.make_parser" => Some(Usage::Sax),
        "xml.dom.minidom.parse" | "xml.dom.minidom.parseString" => Some(Usage::MiniDom),
        "xml.dom.pulldom.parse" | "xml.dom.pulldom.parseString" => Some(Usage::PullDom),
        _ => None,
    }
}
