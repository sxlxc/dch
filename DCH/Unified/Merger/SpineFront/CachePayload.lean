module
public import DCH.Unified.Merger.SpineFront.LocatorInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)
  {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
  {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
  {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

def PayloadAt (g : Heap) (d : Bool) (v : Loc) :=
  v.side = d ∧ (v.base = none ↔ v.virtual = true) ∧
    ∃ row, g.lookup v.cache = some row ∧ ∀ j : Fin 10, j.val < 6 → row j = cacheRow v j

theorem PayloadAt.repair (ok : PayloadAt g b v) (a p c : Loc) (vs : List Loc) :
    PayloadAt (Passage.complete g a p c vs) b v := by
  obtain ⟨side,virt,_,lk,fields⟩ := ok
  refine ⟨side,virt,?_⟩
  unfold Passage.complete repaired retarget
  obtain ⟨_,rd,u⟩ := read_update lk (guardTarget p c) 8 (.ptr (westGuard a c vs).cache)
  obtain ⟨_,get,w⟩ := read_update rd (guardTarget p a) 9 (.ptr (eastGuard a c vs).cache)
  obtain ⟨_,seen,z,_⟩ := Passage.read get a p c vs
  refine ⟨_,seen,fun j hj => ?_⟩
  have n8 : j ≠ 8 := fun e => absurd hj (by rw [e]; decide)
  have n9 : j ≠ 9 := fun e => absurd hj (by rw [e]; decide)
  rw [z j n8 n9,w,ite_eq_right (fun h => n9 h.2),u,ite_eq_right (fun h => n8 h.2)]
  exact fields j hj

include live ov in
theorem old_payload {d} (mv : v ∈ x.lane d) : PayloadAt h d v := by
  obtain ⟨_,rd,fields⟩ := ov.read (live.placed.cache v (List.mem_toFinset.mpr (inAll mv)))
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mv
  obtain ⟨side,virt,_⟩ := (live.graph.lanes d).cells i hi
  refine ⟨side,virt,_,rd,fun j hj => (fields j hj).trans ?_⟩
  exact Function.update_of_ne (show j ≠ 7 by simp [Fin.ext_iff];omega) ..

theorem PacketReady.avoid {m : Full} (ready : PacketReady x a lo hi xs g vs m)
    (mv : v ∈ vs) (w) (mw : w ∈ vs) : Avoids v.cache (pins w) := by
  have lk := (ready.pointers.info v mv).2.2
  constructor
  · intro eq
    change v.cache = w.addr at eq
    obtain ⟨_,rd,ptr,_⟩ := ready.pointers.rows w mw
    rw [←eq,lk] at rd
    cases Option.some.inj rd
    change Word.scalar _ = Word.ptr _ at ptr
    contradiction
  intro eq
  change v.cache = w.node at eq
  obtain ⟨_,_,e⟩ := List.append_of_mem mw
  obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read ready.tagged e
  rw [←eq,lk] at rd
  exact Word.noConfusion (show Word.nil = Word.ptr w.addr from
    congrFun (Option.some.inj rd) 7)

include post live ov in
theorem PostSlab.demoted_payload (edit : PerturbedEdit I K b p xs J G flip)
    {l₀ c n} (rd : FlipCells a ext l₀ c n) :
    PayloadAt (lowered ext x a lo hi l₀ c n) b (single x a lo hi) := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  obtain ⟨side,virt,_,lk,fields⟩ := old_payload live ov mp
  cases Option.some.inj (rd.cacheRead.symm.trans ((post.exterior.cache _ (inAll mp)).trans lk))
  refine ⟨side,?_,demotedCache c,?_,?_⟩
  · change a.pivot.base = none ↔ false = true
    rw [virt,Loc.virtual,post.point edit]
    cases b <;> by_cases m : p ∈ K <;> simp [real,m]
  · change (lowered ..).lookup a.pivot.cache = _
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ rd.distinct.2.2.symm,
      Finmap.lookup_insert_of_ne _ rd.distinct.1,Finmap.lookup_insert]
  intro j hj
  have eq := fields j hj
  have pad : cacheRow a.pivot 5 = .scalar 0 := by
    cases b <;> by_cases m : p ∈ K <;> simp +decide [cacheRow,post.point edit,real,m]
  fin_cases j <;> first | exact eq | rfl | exact eq.trans pad

end DCH.Unified.Merger.SpineFront
