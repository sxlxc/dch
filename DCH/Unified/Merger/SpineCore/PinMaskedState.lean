module
public import DCH.Unified.Merger.SpineCore.PinMaskedTick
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


theorem permitView (live : ViewGraph x r base g tab) (mv : v ∈ x.lane d) :
    Allowed g (schedule x) v.cache 8 := by
  have patch : (⟨v.cache,8,8⟩ : Patch) ∈ (jobs x d .lane).map Phase.lane.patch :=
    List.mem_map.mpr ⟨laneEntry v,List.mem_map_of_mem mv,rfl⟩
  refine ⟨by decide,⟨_,live.placed.cache v (List.mem_toFinset.mpr (inAll mv)),rfl⟩,
    ⟨v.cache,8,8⟩,?_,rfl,.inl rfl⟩
  cases d <;> simp only [schedule,List.mem_append] <;> tauto

theorem updateView (live : ViewGraph x r base g tab) (st : State x g h) (sp : Split k h f)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x) :
    State x g (write h v z) ∧ Split (write k v z) (write h v z) f ∧
    Extract.Pin (write h v z) v (.ptr z.addr) := by
  obtain ⟨_,lk,_⟩ := st.caches v (inAll mv)
  have hit := updField_lookup_self 8 (.ptr z.addr) lk
  obtain ⟨_,rd,_⟩ := siteView live st.toMask mz
  have vz : Valid g (some z.addr) := by
    rintro _ eq
    obtain rfl := Option.some.inj eq
    rw [←st.keys];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have val : Valid g (some v.cache) := by
    rintro _ e
    obtain rfl := Option.some.inj e
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some
      (live.placed.cache v (List.mem_toFinset.mpr (inAll mv))))
  refine ⟨⟨install st.toMask (fun i e => Option.some.inj e ▸ permitView live mv) vz,?_,?_⟩,
    separate sp st.toMask val 8 _,_,hit,Function.update_self ..⟩
  · intro l u p cut
    have far := (away live.graph (inAll mv)).2.2
    have n := site_mem (show u ∈ spine x by simp [cut])
    rw [write,updField_lookup_ne _ _ (show some v.cache ≠ some u.addr from
      fun e => far ((Option.some.inj e).symm ▸ n))]
    exact st.links _ _ _ cut
  intro w mw
  by_cases e : v.cache = w.cache
  · rw [←e];exact ⟨_,hit,.inr ⟨_,mz,Function.update_self ..⟩⟩
  rw [write,updField_lookup_ne _ _ (by simpa using e : some v.cache ≠ some w.cache)]
  exact st.caches w mw

theorem markView (live : ViewGraph x r base g tab) (st : State x g h) (sp : Split k h f)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x) (τ : Params) (c : Columns) :
    State x g (mark x τ c h v z) ∧ Split (mark x τ c k v z) (mark x τ c h v z) f ∧
    (Enabled x v → v.side ≠ z.polarity → c.lo z ≤ (v.eval τ).1 → Extract.Pin (mark x τ c h v z) v (.ptr z.addr)) ∧
    ∀ i, i ≠ v.cache → (mark x τ c h v z).lookup i = h.lookup i := by
  unfold mark
  split
  · obtain ⟨state,out,pin⟩ := updateView live st sp mv mz
    exact ⟨state,out,fun _ _ _ => pin,fun _ e => updField_lookup_ne _ _ (mt Option.some.inj e.symm)⟩
  rename_i n
  exact ⟨st,sp,fun e d p => (n ⟨⟨e,d⟩,p⟩).elim,fun _ _ => rfl⟩


end Pin
end DCH.Unified.Merger.SpineCore.Init
