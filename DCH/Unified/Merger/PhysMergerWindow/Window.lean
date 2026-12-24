module

public import DCH.Unified.Merger.PhysMergerImpl.Post
public import DCH.Unified.Merger.PhysMergerWindow.Roof
public import DCH.Unified.Merger.DirectLinks.Invariant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit (source)
open MergerReplace.Search (atAddr node)
open SymbolicApply (ApplyRegs)

/-- The direct locator representation includes both paired, rank-free tracks. -/
abbrev RepState := DirectLinks.DirectLocatorInv

/-- The block can be suspended or open. Its descriptor and tree are distinct. -/
def BlockAt (h : Rows 10) (side : Bool) (p : Point) (port : Word) :=
  ∃ addr base band next points row reserve tree, port = .ptr addr ∧
    h.lookup addr = some row ∧ Handle base band next ⟨side,points⟩ row reserve tree ∧
    Seed.Contains tree h ∧ addr ∉ tree ∧ p ∈ points

def edge (loc : LocatorTable) (ps : List Point) :=
  Arena.front (ps.map loc.locate) .nil

/-- The numeric positions only index the proof of correspondence. The loader
reads the packet at 0 and the two tagged neighbors at 10 and 11. Ports 2
and 3 name the first and last replacement nodes, or nil for a deletion. -/
structure Boundary {h : Rows 10} {I : Inputs} {side : Bool}
    (a : Track h I side) (L : List Point) (x : Fin 16 → Word) (lo : ℕ) : Prop where
  room : lo + 1 + L.length < (source I side).length
  left : x 10 = .ptr (atAddr a.xs lo)
  right : x 11 = .ptr (atAddr a.xs (lo+1+L.length))
  first : x 2 = if L.isEmpty then .nil else .ptr (atAddr a.xs (lo+1))
  last : x 3 = if L.isEmpty then .nil else .ptr (atAddr a.xs (lo+L.length))
  patch : ∀ k, ∀ hk : k < L.length,
    node (source I side) (lo+1+k) = ⟨L[k],Seed.label side⟩

/-- Physical input after the paired edits. The old index is still resident.
The low bank is independent of the three owner ports in the marking bank.
The temporary roof has no persistent header pointing into it. -/
structure SplicedWindow (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (side : Bool) (p : Point) (L : List Point) (old frame : Rows 10)
    (s : Mem) (a : Fin ApplyRegs → Word) (cache : Update.Cache) (lo : ℕ) : Prop where
  prior : RepState d dir I loc phi old
  edit : LegalReplace I side p L
  removed : p ∉ L
  position : ∃ prefix' suffix, I.side side = prefix' ++ p :: suffix ∧ lo = prefix'.length + 1
  splice : ∃ live, s.heap = live ∪ frame ∧ live.Disjoint frame ∧
    live.keys.card + 3 = old.keys.card + 3*L.length
  root : s.reg 9 = .ptr dir
  base : DirStored10 d frame (I.points ∪ L.toFinset)
  packet : ∃ ads, Packet10 d frame (s.reg 0) L ads ∧ ads.Nodup
  tracks : let J := I.replace side p L
           ∃ (x : Track s.heap J side) (y : Track s.heap J (!side)),
             Boundary x L s.reg lo ∧
             ∀ i < (source J side).length, ∀ k < (source J (!side)).length,
               atAddr x.xs i ≠ atAddr y.xs k
  anchors : ∃ pre post, I.visible = pre ++ p :: post ∧
    s.reg 4 = edge loc pre.reverse ∧ s.reg 5 = edge loc post
  owner : BlockAt s.heap side p (s.reg 6)
  adjacent : s.reg 7 = .nil ∨ ∃ j r, s.reg 7 = .ptr j ∧ s.heap.lookup j = some r ∧
    ∃ b n z u t, Handle b n (r 1) z r u t ∧ Seed.Contains t s.heap
  cached : cache.Stored (I.points ∪ L.toFinset) ⟨a,s.heap⟩ (L.length+2)
  detached : cache.header = none
  privateRoof : ∀ i ∈ cache.roof, i ∉ frame
  privateCenter : ∀ i k, cache.center = some (i,k) → i ∉ frame

namespace SplicedWindow
variable {d : Directory} {dir phi lo : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {old frame : Rows 10}
    {s : Mem} {a : Fin ApplyRegs → Word} {c : Update.Cache}
local notation "J" => I.replace side p L

theorem pool_subset : (J).points ⊆ I.points ∪ L.toFinset := by
  intro q m
  obtain ⟨g,h⟩ := Tie.side_cases m
  by_cases eq : g = side
  · subst g
    have h' : q ∈ DCH.Merger.splice p L (I.side side) := by cases side <;> exact h
    exact Finset.mem_union.mpr ((BridgeCode.splice_mem_source _ _ _ h').imp
      (fun z => Tie.side_in z) List.mem_toFinset.mpr)
  have other : g = !side := by revert eq; cases side <;> cases g <;> decide
  subst g
  exact Finset.mem_union_left _ (Tie.side_in (d:=!side) (by cases side <;> exact h))

theorem load (win : SplicedWindow d dir I loc phi side p L old frame s a c lo) :
    ∃ u xs, Update.Loaded side (some (node (source J side) lo))
      (some (node (source J side) (lo+1+L.length))) L (I.points ∪ L.toFinset) s u a c xs := by
  obtain ⟨h,heap,sep,_⟩ := win.splice
  obtain ⟨x,_,b,_⟩ := win.tracks
  obtain ⟨ads,pkt,_⟩ := win.packet
  have anchor (k : ℕ) (hk : k < (source J side).length) :
      SymbolicApply.TaggedPointRow s.heap (atAddr x.xs k) (node (source J side) k) :=
    ⟨_,x.stored.nodeRow k hk,rfl,rfl,rfl⟩
  have left : lo < (source J side).length := by have := b.room; omega
  have mem (k : ℕ) (hk : k < (source J side).length) :
      node (source J side) k ∈ activePool (I.points ∪ L.toFinset) := by
    have pt := MergerInit.source_pool (I.replace side p L) side _ (show
        node (source J side) k ∈ source J side by simp [node,hk])
    have sub := pool_subset (I:=I) (side:=side) (p:=p) (L:=L)
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.image_mono _ sub) (Finset.image_mono _ sub)) (Finset.image_mono _ sub))
      (Finset.Subset.refl _) pt
  refine Update.load (heap ▸ extendDir sep win.base)
    (fun _ m => Finset.mem_union_right _ (List.mem_toFinset.mpr m))
    (ads:=ads) (by rw [heap];exact Link.extendPacket sep pkt)
    ⟨_,b.left,anchor _ left⟩ ⟨_,b.right,anchor _ b.room⟩ ?_ ?_
  · intro z hz
    simp only [Option.toList_some,List.singleton_append,List.mem_cons,List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl|rfl
    · exact mem _ left
    exact mem _ b.room
  simpa [Patch.window,Patch.tagged,Nat.add_assoc] using win.cached

end SplicedWindow

end DCH.Unified.Merger.PhysMergerWindow
