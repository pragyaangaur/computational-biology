module

public import InternalAnchorDecision

@[expose] public section

def main (args : List String) : IO UInt32 := AndNet.internalAnchorMain args
