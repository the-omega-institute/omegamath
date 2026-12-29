module
public import Init.System.Uri
public import OmegaInit.System.FilePath

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.System.Uri
export _root_.System.Uri (escapeUri fileUriToPath? pathToUri unescapeUri)
end Omega.System.Uri
namespace Omega.System.Uri.UriEscape
export _root_.System.Uri.UriEscape (decodeUri letterA letterF lettera letterf nine rfc3986ReservedChars uriEscapeAsciiChar zero)
end Omega.System.Uri.UriEscape
