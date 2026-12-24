module

public import DCH.Merger.Machine.ClippedOwnerLookup
public import DCH.Merger.Machine.ReplaceClipCursor
import Mathlib.Tactic

/-! A resident clipped index associates the original public occurrence
with its marked row and each current shortcut extent with its two actual
clipped vertex addresses. Source staging preserves these private rows.
The saved room in register 49 reaches both old thread heads. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

structure Resident (h : Storage) (d : Bool) (T : Finset Point) (H : Finset Shortcut) (marks : List MarkedVertex)
    (publicAddr : Point→ℕ) (foot : List ℕ) where
  guards : List CutGuard
  index : CreateShortcuts.Extents T H guards
  get : Shortcut→CutGuard
  handles : ShortcutExtentRepair.Addressed guards get
  address : Shortcut→ℕ
  loc : Point→ℕ
  room : Point→ℕ
  roots : ∀v∈marks,read h (publicAddr v.p) 7=some (.ptr (room v.p))
  mark : ∀v∈marks,Mark h d (room v.p) v get address loc
  privateMarks : ∀v (m : v∈marks),∀i∈(mark v m).rows,i∉foot
  chain : Doubly h ((UpperChain (discretize T H)).map loc)
  privateChain : ∀p∈UpperChain (discretize T H),loc p∉foot

private theorem transport_links {h k f xs tail} (old : Links h f xs tail)
    (keep : ∀i∈xs,∀w,read h i f=some w → read k i f=some w) : Links k f xs tail := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨keep a List.mem_cons_self _ old.1,ih old.2 (fun i m => keep i (.tail _ m))⟩

variable {was : Storage} {s : Mem} {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
  {dir lh rh : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))

theorem from_room (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (t : Mem) (heap : t.heap=s.heap) (keepsRoom : t.reg 49=s.reg 49) (zero : t.reg 5=.nil)
    {G marks} (clipping : Rep S V G marks)
    (index : Resident was d V G marks (SharedHandle.Alignment.locate es) (footprint dir lh rh A B es))
    (v : MarkedVertex) (m : v∈marks) (old : v.p=pivot) :
    ∃ (u : Mem) (cursor : Reestablish.Cursor (UpperChain (discretize V G)) v.p.1),
      ((lookup d).code 5).Runs t u 19 t.size ∧ u.heap=t.heap ∧
      u.reg 173=name (cursor.before.map index.loc).head? ∧ u.reg 174=name (cursor.after.map index.loc).head? ∧
      Links u.heap 1 (cursor.before.map index.loc) .nil ∧ Links u.heap 6 (cursor.after.map index.loc) .nil ∧
      ∀i : Reg,i.val<170 → u.reg i=t.reg i := by
  obtain ⟨oldRoom,source,stored⟩ := post.oldRoom
  have registered := index.roots _ m
  rw [old] at registered
  have same := Word.ptr.inj (Option.some.inj (source.symm.trans registered))
  have at_ : t.reg 49=.ptr (index.room v.p) := by rw [keepsRoom,stored,same,old]
  have kept (i : ℕ) (isPrivate : i∉footprint dir lh rh A B es) (f : Fin 9) (w : Word) (old : read was i f=some w) :
      read t.heap i f=some w := heap ▸ post.privateRows i isPrivate f w old
  have rows := (index.mark _ m).copy (fun i hi => kept i (index.privateMarks _ m i hi))
  have aux (i : ℕ) (mem : i∈(UpperChain (discretize V G)).map index.loc) : ∀f w,read was i f=some w → read t.heap i f=some w := by
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
    exact kept (index.loc p) (index.privateChain _ pm)
  have chain : Doubly t.heap ((UpperChain (discretize V G)).map index.loc) :=
    ⟨transport_links index.chain.forward (fun i m => aux i m 6),
      transport_links index.chain.backward (fun i m => aux i (List.mem_reverse.mp m) 1)⟩
  have vert : v.p∈upperVertices V := mem_upperChain.mp (clipping.points ▸ List.mem_map_of_mem m)
  exact run d t v vert (clipping.owners _ m) clipping.separate index.index index.get index.handles index.address index.loc _ rows chain at_ zero

end DCH.Merger.Physical.PaperReplace.ClippedLookup
