module
public import DCH.Unified.Merger.SpineCore.PinTick
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

structure Result (x : Data) (τ : Params) (c : Columns) (h k : Heap)
    (vs : List Loc) (zs : List SiteData) : Prop where
  off : ∀ i, i ∉ vs.map Loc.cache → k.lookup i = h.lookup i
  assign : Assigned x τ c h → Assigned x τ c k
  made : ∀ v ∈ vs, Enabled x v → ∀ z ∈ zs, (v.eval τ).1 ∈ Set.Ico (c.lo z) (c.hi z) →
    v.side ≠ z.polarity → Extract.Pin k v (.ptr z.addr)

theorem Result.skip (sv : Survey x r g τ c) {pre : List Loc} (cut : x.lane d = pre ++ v::vs)
    (past : c.hi z ≤ (v.eval τ).1) (res : Result x τ c h k (v::vs) zs) :
    Result x τ c h k (v::vs) (z::zs) := by
  refine ⟨res.off,res.assign,?_⟩
  intro w mw active y my pos
  rcases List.mem_cons.mp my with rfl|my
  · have ord := sv.sorted d
    rw [cut] at ord
    rcases List.mem_cons.mp mw with rfl|mw
    · exact (pos.2.not_ge past).elim
    exact (pos.2.not_ge (past.trans ((List.pairwise_cons.mp
      (List.pairwise_append.mp ord).2.1).1 _ mw).le)).elim
  exact res.made _ mw active _ my pos

theorem mark_assigned (live : LiveGraph x r base g tab) (mv : v ∈ x.all) (mz : z ∈ spine x)
    (here : (v.eval τ).1 < c.hi z) (prior : Assigned x τ c h) :
    Assigned x τ c (mark x τ c h v z) := by
  rw [mark]
  split
  · rename_i yes
    intro w mw row lk
    rw [write] at lk
    by_cases same : v = w
    · subst w
      cases read : h.lookup v.cache with
      | none => simp [updField,read] at lk
      | some q =>
        rw [updField_lookup_self _ _ read] at lk
        cases Option.some.inj lk
        exact .inr ⟨yes.1.1,_,mz,Function.update_self ..,⟨yes.2,here⟩,yes.1.2⟩
    have ne := (live.graph.separate mv mw).2 same |>.2
    rw [updField_lookup_ne _ _ (mt Option.some.inj ne)] at lk
    exact prior _ mw _ lk
  exact prior

theorem Result.visit (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    {pre : List Loc} {l : List SiteData} (cut : x.lane d = pre ++ v::vs)
    (chain : spine x = l ++ z::zs) (here : (v.eval τ).1 < c.hi z)
    (pin : Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 → Extract.Pin (mark x τ c h v z) v (.ptr z.addr))
    (off : ∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i)
    (res : Result x τ c (mark x τ c h v z) k vs (z::zs)) :
    Result x τ c h k (v::vs) (z::zs) := by
  constructor
  · intro i mi
    rw [List.map_cons,List.mem_cons,not_or] at mi
    exact (res.off i mi.2).trans (off i mi.1)
  · have mv : v ∈ x.lane d := by simp [cut]
    exact fun prior => res.assign (mark_assigned live (inAll mv) (by simp [chain]) here prior)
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
      rw [cut,List.map_append,List.map_cons] at lane
      unfold Extract.Pin
      rw [res.off _ (List.nodup_cons.mp (List.nodup_append.mp lane).2.1).1]
      exact fun diff => pin active diff pos.1
    have ord := sv.order.sorted
    rw [chain] at ord
    exact (here.not_ge (((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
      y my).trans pos.1)).elim
  exact res.made w mw active y my pos

end Pin

end DCH.Unified.Merger.SpineCore.Init
