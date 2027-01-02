<?php

if (PHP_VERSION !== '8.5.3' || PHP_INT_SIZE !== 8 || ini_get('short_open_tag')) {
    throw new RuntimeException('Expected 64-bit PHP 8.5.3 with short tags off');
}

require __DIR__ . '/vocabulary.php';

foreach (['echo (void)$x;' => false, 'for ((void)$x;;(void)$x) {}' => true,
          'for (;(void)$x;) {}' => false, 'for (;(void)$x,$y;) {}' => true] as $body => $accept) {
    $src = '<?php ' . $body;
    try {
        $parsed = token_get_all($src, TOKEN_PARSE);
        if (!$accept || $parsed !== token_get_all($src)) {
            throw new RuntimeException('Unexpected void cast result for ' . $body);
        }
    } catch (ParseError $e) {
        if ($accept) {
            throw $e;
        }
    }
}

function probe(string $text): void
{
    $src = '<?php ' . $text;
    $issues = [];
    set_error_handler(static function (int $severity, string $message) use (&$issues): bool {
        $issues[] = [$severity, $message];
        return true;
    });
    try {
        $raw = token_get_all($src);
        if ($issues || $raw[0] !== [T_OPEN_TAG, '<?php ', 1]) {
            throw new RuntimeException('Unexpected raw scan for ' . bin2hex($src));
        }
        [$kind, $token] = $raw[1] === '(' ? [40, '('] : $raw[1];
        if (!str_starts_with($text, $token)) {
            throw new RuntimeException('Wrong token spelling for ' . bin2hex($src));
        }
        $error = 0;
        try {
            if (token_get_all($src, TOKEN_PARSE) !== $raw) {
                throw new RuntimeException('Unexpected parser feedback for ' . bin2hex($src));
            }
        } catch (ParseError $e) {
            $error = $e->getMessage() === 'The (real) cast has been removed, use (float) instead' ? 2 : 1;
        }
    } finally {
        restore_error_handler();
    }
    $warning = 0;
    if ($issues) {
        $messages = [
            'Non-canonical cast (integer) is deprecated, use the (int) cast instead' => T_INT_CAST,
            'Non-canonical cast (double) is deprecated, use the (float) cast instead' => T_DOUBLE_CAST,
            'Non-canonical cast (binary) is deprecated, use the (string) cast instead' => T_STRING_CAST,
            'Non-canonical cast (boolean) is deprecated, use the (bool) cast instead' => T_BOOL_CAST,
        ];
        $warning = $messages[$issues[0][1]] ?? 0;
        if ($warning === 0 || count($issues) !== 1 || $issues[0][0] !== E_DEPRECATED) {
            throw new RuntimeException('Unexpected diagnostics for ' . bin2hex($src));
        }
    }
    echo implode(' ', [$kind, 6 + strlen($token), $error, $warning, ...unpack('C*', $src)]), "\n";
}

foreach (['int', 'integer', 'float', 'double', 'real', 'string', 'binary', 'array',
          'object', 'bool', 'boolean', 'unset', 'void'] as $name) {
    foreach (variants($name) as $word) {
        probe("($word)\$x;");
        probe("( \t$word\t )\$x;");
    }
    for ($i = 0; $i < 256; ++$i) {
        $byte = chr($i);
        probe("($byte$name)\$x;");
        probe("($name$byte)\$x;");
    }
}
