import { parse, ts } from './oracle.mjs'

const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true })

export function parseBytes(fileName, bytes) {
  if (!(bytes instanceof Uint8Array)) throw new TypeError('Expected source bytes')
  return parse(fileName, utf8.decode(bytes))
}

export function sourceView(file) {
  const { text } = file
  if (!text.isWellFormed()) throw new TypeError('Unpaired surrogate in source text')
  const bytes = Buffer.from(text, 'utf8')
  if (bytes.length > 0xffffffff) throw new RangeError('Source exceeds the byte table limit')
  const offsets = new Uint32Array(text.length + 1)
  let pos = 0
  for (let i = 0; i < bytes.length; i++) {
    const byte = bytes[i]
    if ((byte & 0xc0) === 0x80) continue
    offsets[pos++] = i
    if (byte >= 0xf0) offsets[pos++] = i
  }
  offsets[pos] = bytes.length

  function offset(index) {
    if (!Number.isInteger(index) || index < 0 || index > text.length ||
        (index > 0 && offsets[index] === offsets[index - 1])) {
      throw new RangeError(`Invalid UTF-16 boundary ${index}`)
    }
    return offsets[index]
  }

  function utf16(byte) {
    let low = 0
    let high = offsets.length
    while (low < high) {
      const mid = Math.floor((low + high) / 2)
      if (offsets[mid] < byte) low = mid + 1
      else high = mid
    }
    if (!Number.isInteger(byte) || offsets[low] !== byte) {
      throw new RangeError(`Invalid UTF-8 boundary ${byte}`)
    }
    return low
  }

  function range(start, end) {
    if (start > end) throw new RangeError('Reversed source range')
    return [offset(start), offset(end)]
  }

  function span(node) {
    if (node === file) return [0, bytes.length]
    if (node.getSourceFile() !== file) throw new TypeError('Node belongs to another file')
    const start = node.kind === ts.SyntaxKind.JsxText ? node.pos : node.getStart(file, false)
    return range(start, node.end)
  }

  function raw(node) {
    const [start, end] = span(node)
    return bytes.toString('utf8', start, end)
  }

  function diagnostic({ file: owner, start, length }) {
    if (owner && owner !== file) throw new TypeError('Diagnostic belongs to another file')
    if (!Number.isInteger(length)) throw new RangeError('Missing diagnostic length')
    return range(start, start + length)
  }

  return { offset, utf16, span, raw, diagnostic }
}
