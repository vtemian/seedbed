import SeedbedPython.Funs

namespace seedbed_python

namespace lexer.cursor
export lexer.ascii (byte_at is_digit is_name_start is_name_continue is_line_end)
end lexer.cursor

namespace lexer.encoding
export lexer.ascii (ascii_block ascii_block_loop ASCII_BLOCK_WIDTH)
end lexer.encoding

namespace check
export lexer.ascii (byte_at is_digit)
export lexer.string (is_quote)
export parser (is_significant)
end check

end seedbed_python
