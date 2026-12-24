module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCanonical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLinked
import Mathlib.Tactic

/-! Original hull links survive the replacement of the search lane. Inserted points start with both links null. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane


open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)


open DisjointCoreBack
variable {word : Word} {j : Fin 10}

theorem preserved_rim (lk : Hull.Field h i j word) (pos : 8 ≤ j.val)
    (lo hi : Loc) (e : Option Endpoints) :
    Hull.Field (DisjointCoreWindow.linked h (pins lo) (pins hi) e) i j word := by
  cases e <;> simp only [DisjointCoreWindow.linked,joinPair]
  all_goals repeat' first | exact lk | apply Hull.Field.keep _ (Or.inr (by omega))

def PriorRim (x : Data) (pivot : ℕ) (v : Loc) (h : Heap) :=
  ∃ l r, (if v.addr = pivot then l = Word.nil ∧ r = Word.nil else x.hullLinks v l r) ∧
    Hull.Field h v.addr 8 l ∧ Hull.Field h v.addr 9 r

include w
theorem Linked.priorRim (m : v ∈ y.lane d) :
    PriorRim x (u p) v (laneHeap a (tab a.pivot) h patch lo hi e) := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  have join := w.join
  rcases w.parts m with ⟨old,ne⟩|⟨_,fresh⟩
  · have mv := inAll old
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    have mem := join.old.stored.loc rem
    have off := fun hit => join.dis v.addr hit mem
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    have prior : (patch ∪ stripped a (tab a.pivot) h).lookup v.addr = h.lookup v.addr := by
      rw [Finmap.lookup_union_right off,stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,
        Finmap.lookup_erase_ne mem.2.1,Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1]
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp old
    obtain ⟨_,_,_,l,r,hull,lk⟩ := (live.graph.lanes d).cells _ lt
    have rd := prior.trans (loc_read live ov mv (live.placed.loc _ (List.mem_toFinset.mpr mv) _ lk))
    refine ⟨l,r,?_,preserved_rim ⟨_,rd,rfl⟩ (by decide) _ _ _,
      preserved_rim ⟨_,rd,rfl⟩ (by decide) _ _ _⟩
    rw [←w.inside.pointer,ite_eq_right mem.1]
    exact hull
  obtain ⟨row,lk,l,r⟩ := w.blank_rim v fresh
  have rd : (patch ∪ stripped a (tab a.pivot) h).lookup v.addr = some row := TieBookWrapper.leftRead lk
  refine ⟨.nil,.nil,?_,preserved_rim ⟨_,rd,l⟩ (by decide) _ _ _,
    preserved_rim ⟨_,rd,r⟩ (by decide) _ _ _⟩
  have out : v.addr ∉ x.hull.map Loc.addr := by
    intro hit
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp hit
    have mem := live.placed.old (lane_base live.view (loc_key (live.graph.hull mz)))
    rw [←Finmap.mem_keys,←ov.keys,eq] at mem
    exact w.fresh.1 _ (Finmap.mem_of_lookup_eq_some lk) (Finmap.mem_keys.mp mem)
  split
  · exact ⟨rfl,rfl⟩
  rw [Data.hullLinks,ite_eq_right out]
  exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
