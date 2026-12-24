module

public import SharedDecision

@[expose] public section

def main (args : List String) : IO UInt32 := AndNet.sharedMain args
