module
public import DCH.Unified.Merger.SpineBack.Jump
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

theorem skipSite (sv : Survey x r g τ c) (p : Track x d (v::vs) more)
    (past : c.hi z ≤ (v.eval τ).1) (res : Result x τ c h k (v::vs) zs) :
    Result x τ c h k (v::vs) (z::zs) := by
  refine ⟨res.off,res.assign,?_⟩
  intro w mw active y my pos
  rcases List.mem_cons.mp my with rfl|my
  · have ord := (sv.sorted d).sublist p.sub
    rcases List.mem_cons.mp mw with rfl|mw
    · exact (pos.2.not_ge past).elim
    exact (pos.2.not_ge (past.trans ((List.pairwise_cons.mp ord).1 _
      (List.mem_append_left _ mw)).le)).elim
  exact res.made _ mw active _ my pos

theorem nextVertex (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (p : Track x d (v::vs) more) (chain : spine x = l ++ z::(zs ++ post))
    (here : (v.eval τ).1 < c.hi z)
    (pin : Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 → Extract.Pin (mark x τ c h v z) v (.ptr z.addr))
    (off : ∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i)
    (res : Result x τ c (mark x τ c h v z) k vs (z::zs)) :
    Result x τ c h k (v::vs) (z::zs) := by
  constructor
  · intro i mi
    rw [List.map_cons,List.mem_cons,not_or] at mi
    exact (res.off i mi.2).trans (off i mi.1)
  · have mv : v ∈ x.lane d := p.sub.subset (List.mem_append_left _ List.mem_cons_self)
    exact fun prior => res.assign (Pin.mark_assigned live (inAll mv) (by simp [chain]) here prior)
  intro w mw active y my pos
  rcases List.mem_cons.mp mw with rfl|mw
  · rcases List.mem_cons.mp my with rfl|my
    · have nd := (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).1).1).1
      have caches := (List.nodup_append.mp nd).2.1
      rw [Data.all,List.map_append] at caches
      have lane : ((x.lane d).map Loc.cache).Nodup := by
        cases d
        · exact (List.nodup_append.mp caches).1
        exact (List.nodup_append.mp caches).2.1
      have simple := lane.sublist (p.sub.map Loc.cache)
      have ne := (List.nodup_cons.mp (List.nodup_append.mp
        (by rwa [List.map_append] at simple : ((w::vs).map Loc.cache ++ more.map Loc.cache).Nodup)).1).1
      unfold Extract.Pin
      rw [res.off _ ne]
      exact fun diff => pin active diff pos.1
    have ord := sv.order.sorted
    rw [chain] at ord
    exact (here.not_ge (((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
      y (List.mem_append_left _ my)).trans pos.1)).elim
  exact res.made w mw active y my pos

theorem markEnds (live : LiveGraph x r base g tab) (ends : CutEndpoints x h) (mv : v ∈ x.all)
    (off : ∀ i, i ≠ v.cache → k.lookup i = h.lookup i) : CutEndpoints x k := by
  intro d q n
  rw [off _ (fun e => (away live.graph mv).2.1 (e ▸ List.mem_map_of_mem (Cut.both n)))]
  exact ends d q n

end DCH.Unified.Merger.SpineBack
