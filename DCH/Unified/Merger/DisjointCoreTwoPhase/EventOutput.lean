module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventOrder
public import DCH.Unified.Merger.DisjointCoreBack.Events
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack PerturbCmp Filter

namespace Emit

/-- Boundary occurrences arrive in reverse sweep order. Multiple occurrences
of one contact share a divider, but own separate list rows. -/
structure Occurrences (xs : List Event) (τ : Params) (A B : Inputs) : Prop where
  rows : ∃ (f : Word → Point) (moved : Finset Point) (l r : ℝ),
    (∀ e ∈ xs, (label f e).1 = e.query.z.evalX τ ∧ (label f e).1 ∈ Set.Icc l r) ∧
    xs.Pairwise (fun a b => (label f b).1 ≤ (label f a).1) ∧ Coherent f xs ∧
    ((xs.map (label f)).toFinset : Set Point) =
      (B.equalities \ A.equalities) ∪ (moved : Set Point) ∧
    (moved : Set Point) ⊆ B.equalities ∧ moved.card ≤ 6

theorem Occurrences.schedule {xs : List Event} {τ : Params} {A B : Inputs}
    (src : Occurrences xs τ A B) :
    let ys := collect xs []
    ScheduleAt ys τ A B ∧ ∃ f moved l r, (moved : List Point).length ≤ 6 ∧
      (ys.map f).Pairwise (fun a b => a.1 < b.1) ∧ ∀ e ∈ ys,
        f e ∈ moved ∨ f e ∈ B.equalities \ A.equalities ∧ (f e).1 ∈ Set.Icc l r := by
  intro ys
  obtain ⟨f,moved,l,r,geo,rev,coh,all,sub,cap⟩ := src.rows
  obtain ⟨ord,eq⟩ := order_collect (ys:=[]) f rev (by simp) (by simp) (by simpa using coh)
  rw [List.append_nil] at eq
  have out : ((ys.map (label f)).toFinset : Set Point) =
      (B.equalities \ A.equalities) ∪ (moved : Set Point) := by rw [show _ = _ from eq,all]
  have loc (e) (m : e ∈ ys) :
      (label f e).1 = e.query.z.evalX τ ∧ (label f e).1 ∈ Set.Icc l r := by
    obtain ⟨b,h,k,q,_⟩ := origin m
    rw [List.append_nil] at h
    unfold label
    rw [← k,← q]
    exact geo b h
  refine ⟨⟨label f,moved,fun e h => (loc e h).1,ord.imp (fun h => h.le),
    ord.imp (fun h a => h.ne (congrArg Prod.fst a)),out,sub,cap⟩,
    label f,moved.toList,l,r,by simpa using cap,ord,?_⟩
  intro e h
  have m : label f e ∈ ((ys.map (label f)).toFinset : Set Point) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,h,rfl⟩)
  rw [out] at m
  exact m.elim (fun a => .inr ⟨a,(loc e h).2⟩) (fun a => .inl (Finset.mem_toList.mpr a))

end Emit

def emitEventsRoutine : Machine := embed Emit.drain

open Emit in
theorem emitEventsRoutine_runs {s : State} {phy : Heap} {pool : Finset Point} {es : Entries}
    {I J : Inputs} {K G : Finset Point} {q : Point} {side flip : Bool} {L : List Point}
    {xs : List Event} (edit : PerturbedEdit I K side q L J G flip)
    (cur : (low s).reg 0 = headE xs) (src : LocalSearch.Stream s.heap phy pool es xs)
    (nd : (xs.map Event.slot).Nodup)
    (geom : ∀ᶠ τ in levels, Occurrences xs τ (painted τ I K) (painted τ J G)) :
    let ys := collect xs []
    ∃ t, emitEventsRoutine.Runs s t (16*xs.length+7) s.size ∧ saved t = saved s ∧
      (low t).reg 0 = headE ys ∧ LocalSearch.Stream t.heap phy pool es ys ∧
      (ys.map Event.slot).Nodup ∧ t.size + xs.length = s.size + ys.length ∧
      (∀ i ∉ xs.map Event.slot, t.heap.lookup i = s.heap.lookup i) ∧
      (∀ᶠ τ in levels, ScheduleAt ys τ (painted τ I K) (painted τ J G)) ∧
      ys.length ≤ 2*L.length+12 := by
  intro ys
  obtain ⟨u,go,h,seq,unq,sz,fr⟩ := Emit.drain_runs cur src nd
  obtain ⟨t,run,out,k⟩ := embed_runs go
  have hp : t.heap = u.heap := congrArg Store.heap out
  refine ⟨t,run,k,by rw [out];exact h,by rw [hp];exact seq,unq,?_,by rw [hp];exact fr,
    geom.mono fun _ a => a.schedule.1,?_⟩
  · change (low t).size + _ = _
    rw [out];exact sz
  obtain ⟨τ,a,b⟩ := (geom.and (stream_bound edit)).exists
  obtain ⟨f,m,l,r,cap,ord,mem⟩ := a.schedule.2
  exact b l r ys f m cap ord mem

end DCH.Unified.Merger.DisjointCoreTwoPhase
