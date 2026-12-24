module
public import DCH.Unified.Merger.DisjointCore.Rows

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open DisjointCore

/-- One unit for each unmarked vertex and each active shortcut. -/
def energy (x : Data) :=
  (x.all.filter (fun v => v.shortcut.isNone)).length +
    (x.cuts false).length + (x.cuts true).length

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
