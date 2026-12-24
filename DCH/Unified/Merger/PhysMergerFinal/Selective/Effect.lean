module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Upper
import Mathlib.Tactic

/-! A write preserves every pin that already pointed to its current column. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open Set

def Located (τ : Params) (c : Columns) (v : Loc) (z : SiteData) :=
  (v.eval τ).1 ∈ Ico (c.lo z) (c.hi z)

theorem same_column (ord : Ordered x c) {y : SiteData} (mz : z ∈ spine x) (my : y ∈ spine x)
    (p : Located τ c v z) (q : Located τ c v y) : y = z := by
  obtain ⟨a,b,eq⟩ := List.append_of_mem mz
  have sorted := ord.sorted
  rw [eq] at sorted my
  rcases List.mem_append.mp my with before|after_
  · have le := (List.pairwise_append.mp sorted).2.2 _ before _ List.mem_cons_self
    exact (q.2.not_ge (le.trans p.1)).elim
  rcases List.mem_cons.mp after_ with same|later
  · exact same
  have le := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ later
  exact (p.2.not_ge (le.trans q.1)).elim

structure Effect (x : Data) (τ : Params) (c : Columns) (h k : Heap) (vs : List Loc)
    (zs : List SiteData) : Prop where
  assign : Assigned x τ c h → Assigned x τ c k
  off : ∀ i, i ∉ x.all.map Loc.cache → k.lookup i = h.lookup i
  carry : ∀ v ∈ x.all, ∀ z ∈ spine x, Located τ c v z →
    Extract.Pin h v (.ptr z.addr) → Extract.Pin k v (.ptr z.addr)
  written : ∀ v ∈ vs, Enabled x v → ∀ z ∈ zs, Located τ c v z → v.side ≠ z.polarity →
    Extract.Pin k v (.ptr z.addr)

theorem Effect.empty (clear : ∀ v ∈ vs, Enabled x v → ∀ z ∈ zs, Located τ c v z →
    v.side ≠ z.polarity → False) : Effect x τ c h h vs zs :=
  ⟨id,fun _ _ => rfl,fun _ _ _ _ _ => id,fun _ mv e _ mz p d => (clear _ mv e _ mz p d).elim⟩

theorem Effect.append {j : Heap} (left : Effect x τ c h j vs [z])
    (right : Effect x τ c j k vs zs) (sub : vs ⊆ x.all) (mz : z ∈ spine x) :
    Effect x τ c h k vs (z::zs) := by
  refine ⟨right.assign ∘ left.assign,fun i n => (right.off i n).trans (left.off i n),
    fun v mv z m p pin => right.carry _ mv _ m p (left.carry _ mv _ m p pin),?_⟩
  intro v mv e u m p n
  rcases List.mem_cons.mp m with rfl|m
  · exact right.carry v (sub mv) _ mz p (left.written _ mv e _ List.mem_cons_self p n)
  exact right.written _ mv e _ m p n

theorem Effect.extend {tail : List Loc} (skip : Skips x vs tail)
    (res : Effect x τ c h k tail zs) : Effect x τ c h k vs zs := by
  obtain ⟨⟨mid,rfl,hidden⟩,_⟩ := skip
  refine ⟨res.assign,res.off,res.carry,?_⟩
  intro v mv en
  exact res.written _ ((List.mem_append.mp mv).resolve_left fun m => hidden _ m en) en

theorem Effect.visit (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (mv : v ∈ x.all) (mz : z ∈ spine x) (low : (v.eval τ).1 < c.hi z)
    (pin : Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 →
        Extract.Pin (mark x τ c h v z) v (.ptr z.addr))
    (off : ∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i)
    (rest : Effect x τ c (mark x τ c h v z) k vs [z]) :
    Effect x τ c h k (v::vs) [z] := by
  refine ⟨rest.assign ∘ Pin.mark_assigned live mv mz low,?_,?_,?_⟩
  · intro i n
    exact (rest.off _ n).trans (off _ (fun eq => n (eq ▸ List.mem_map_of_mem mv)))
  · intro w mw y my p old
    apply rest.carry _ mw _ my p
    by_cases same : v = w
    · subst w
      by_cases can : (Enabled x v ∧ v.side ≠ z.polarity) ∧ c.lo z ≤ (v.eval τ).1
      · obtain rfl := same_column sv.order mz my (show Located τ c v z from ⟨can.2,low⟩) p
        exact pin can.1.1 can.1.2 can.2
      rw [mark,ite_eq_right can]
      exact old
    unfold Extract.Pin
    rw [off _ ((live.graph.separate mv mw).2 same).2.symm]
    exact old
  intro w mw e y m p dir
  rcases List.mem_cons.mp mw with rfl|m'
  · obtain rfl := List.mem_singleton.mp m
    exact rest.carry _ mv _ mz p (pin e dir p.1)
  exact rest.written _ m' e _ m p dir

end DCH.Unified.Merger.PhysMergerFinal.Selective
