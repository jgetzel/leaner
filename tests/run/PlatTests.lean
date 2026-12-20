def main : IO Unit := do
  IO.println s!"bits {System.Platform.numBits} windows {System.Platform.isWindows} osx {System.Platform.isOSX} emscripten {System.Platform.isEmscripten} target {System.Platform.target}"
