use crate::token::TokenKind;

fn ordinary(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Identifier
            | TokenKind::KwImplements
            | TokenKind::KwInterface
            | TokenKind::KwLet
            | TokenKind::KwPackage
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwPublic
            | TokenKind::KwStatic
            | TokenKind::KwYield
            | TokenKind::KwAbstract
            | TokenKind::KwAccessor
            | TokenKind::KwAs
            | TokenKind::KwAsserts
            | TokenKind::KwAssert
            | TokenKind::KwAny
            | TokenKind::KwAsync
            | TokenKind::KwAwait
            | TokenKind::KwBoolean
            | TokenKind::KwConstructor
            | TokenKind::KwDeclare
            | TokenKind::KwGet
            | TokenKind::KwInfer
            | TokenKind::KwIntrinsic
            | TokenKind::KwIs
            | TokenKind::KwKeyof
            | TokenKind::KwModule
            | TokenKind::KwNamespace
            | TokenKind::KwNever
            | TokenKind::KwOut
            | TokenKind::KwReadonly
            | TokenKind::KwRequire
            | TokenKind::KwNumber
            | TokenKind::KwObject
            | TokenKind::KwSatisfies
            | TokenKind::KwSet
            | TokenKind::KwString
            | TokenKind::KwSymbol
            | TokenKind::KwType
            | TokenKind::KwUndefined
            | TokenKind::KwUnique
            | TokenKind::KwUnknown
            | TokenKind::KwUsing
            | TokenKind::KwFrom
            | TokenKind::KwGlobal
            | TokenKind::KwBigint
            | TokenKind::KwOverride
            | TokenKind::KwOf
            | TokenKind::KwDefer
    )
}

fn property(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Identifier
            | TokenKind::KwBreak
            | TokenKind::KwCase
            | TokenKind::KwCatch
            | TokenKind::KwClass
            | TokenKind::KwConst
            | TokenKind::KwContinue
            | TokenKind::KwDebugger
            | TokenKind::KwDefault
            | TokenKind::KwDelete
            | TokenKind::KwDo
            | TokenKind::KwElse
            | TokenKind::KwEnum
            | TokenKind::KwExport
            | TokenKind::KwExtends
            | TokenKind::KwFalse
            | TokenKind::KwFinally
            | TokenKind::KwFor
            | TokenKind::KwFunction
            | TokenKind::KwIf
            | TokenKind::KwImport
            | TokenKind::KwIn
            | TokenKind::KwInstanceof
            | TokenKind::KwNew
            | TokenKind::KwNull
            | TokenKind::KwReturn
            | TokenKind::KwSuper
            | TokenKind::KwSwitch
            | TokenKind::KwThis
            | TokenKind::KwThrow
            | TokenKind::KwTrue
            | TokenKind::KwTry
            | TokenKind::KwTypeof
            | TokenKind::KwVar
            | TokenKind::KwVoid
            | TokenKind::KwWhile
            | TokenKind::KwWith
            | TokenKind::KwImplements
            | TokenKind::KwInterface
            | TokenKind::KwLet
            | TokenKind::KwPackage
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwPublic
            | TokenKind::KwStatic
            | TokenKind::KwYield
            | TokenKind::KwAbstract
            | TokenKind::KwAccessor
            | TokenKind::KwAs
            | TokenKind::KwAsserts
            | TokenKind::KwAssert
            | TokenKind::KwAny
            | TokenKind::KwAsync
            | TokenKind::KwAwait
            | TokenKind::KwBoolean
            | TokenKind::KwConstructor
            | TokenKind::KwDeclare
            | TokenKind::KwGet
            | TokenKind::KwInfer
            | TokenKind::KwIntrinsic
            | TokenKind::KwIs
            | TokenKind::KwKeyof
            | TokenKind::KwModule
            | TokenKind::KwNamespace
            | TokenKind::KwNever
            | TokenKind::KwOut
            | TokenKind::KwReadonly
            | TokenKind::KwRequire
            | TokenKind::KwNumber
            | TokenKind::KwObject
            | TokenKind::KwSatisfies
            | TokenKind::KwSet
            | TokenKind::KwString
            | TokenKind::KwSymbol
            | TokenKind::KwType
            | TokenKind::KwUndefined
            | TokenKind::KwUnique
            | TokenKind::KwUnknown
            | TokenKind::KwUsing
            | TokenKind::KwFrom
            | TokenKind::KwGlobal
            | TokenKind::KwBigint
            | TokenKind::KwOverride
            | TokenKind::KwOf
            | TokenKind::KwDefer
    )
}

fn generic_type(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Identifier
            | TokenKind::KwBreak
            | TokenKind::KwCase
            | TokenKind::KwCatch
            | TokenKind::KwClass
            | TokenKind::KwConst
            | TokenKind::KwContinue
            | TokenKind::KwDebugger
            | TokenKind::KwDefault
            | TokenKind::KwDelete
            | TokenKind::KwDo
            | TokenKind::KwElse
            | TokenKind::KwEnum
            | TokenKind::KwExport
            | TokenKind::KwExtends
            | TokenKind::KwFinally
            | TokenKind::KwFor
            | TokenKind::KwIf
            | TokenKind::KwIn
            | TokenKind::KwInstanceof
            | TokenKind::KwReturn
            | TokenKind::KwSuper
            | TokenKind::KwSwitch
            | TokenKind::KwThrow
            | TokenKind::KwTry
            | TokenKind::KwVar
            | TokenKind::KwWhile
            | TokenKind::KwWith
            | TokenKind::KwImplements
            | TokenKind::KwInterface
            | TokenKind::KwLet
            | TokenKind::KwPackage
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwPublic
            | TokenKind::KwStatic
            | TokenKind::KwYield
            | TokenKind::KwAbstract
            | TokenKind::KwAccessor
            | TokenKind::KwAs
            | TokenKind::KwAsserts
            | TokenKind::KwAssert
            | TokenKind::KwAsync
            | TokenKind::KwAwait
            | TokenKind::KwConstructor
            | TokenKind::KwDeclare
            | TokenKind::KwGet
            | TokenKind::KwIntrinsic
            | TokenKind::KwIs
            | TokenKind::KwModule
            | TokenKind::KwNamespace
            | TokenKind::KwOut
            | TokenKind::KwRequire
            | TokenKind::KwSatisfies
            | TokenKind::KwSet
            | TokenKind::KwType
            | TokenKind::KwUsing
            | TokenKind::KwFrom
            | TokenKind::KwGlobal
            | TokenKind::KwOverride
            | TokenKind::KwOf
            | TokenKind::KwDefer
    )
}

#[derive(Clone, Copy)]
pub enum NameRole {
    Ordinary,
    Property,
    GenericType,
}

impl NameRole {
    #[must_use]
    pub fn accepts(self, kind: TokenKind) -> bool {
        match self {
            Self::Ordinary => ordinary(kind),
            Self::Property => property(kind),
            Self::GenericType => generic_type(kind),
        }
    }
}
