module

public import DCH.Unified.Merger.GuardWindowBridge.Retire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Removal
open RemoveBridges
variable {a : Damage} {xs : List Site}

def owners (xs : List Site) := xs.reverse.filterMap Site.owner

/-- One site owns each bridge. An equality and an incident edge may name
the same owner. Command rows are detached at entry, with no link condition. -/
structure Index (a : Damage) (xs : List Site) : Prop where
  incident : a.incident ⊆ ((owners xs).map Bridge.edge).toFinset
  lost : ∀ p ∈ a.lost, a.partner p ∈ (owners xs).map Bridge.edge
  single : ((owners xs).map Bridge.edge).Nodup
  fields : ∀ b ∈ owners xs, b.a.map BridgeCode.Saved.pair = a.get b.edge false ∧
    b.b.map BridgeCode.Saved.pair = a.get b.edge true
  unique : (((owners xs).flatMap Bridge.entries).map BridgeCode.Saved.pair).Nodup

theorem selected (a : Damage) (xs : List Site) :
    picked a xs = (owners xs).filter (fun b => decide (b.edge ∈ a.bridges)) := by
  unfold picked owners
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    rw [List.filterMap_cons,List.filterMap_cons,ih,pick]
    cases x.owner with
    | none => rfl
    | some b => by_cases m : b.edge ∈ a.bridges <;> simp [Option.filter,m]

theorem Index.exact (rep : Index a xs) :
    ((picked a xs).map Bridge.edge).toFinset = a.bridges ∧ (picked a xs).length ≤ 6 ∧
      BridgeCode.savedPairs (tape a xs) = a.pairs ∧
      ((tape a xs).map BridgeCode.Saved.pair).Nodup := by
  have sub : List.Sublist (picked a xs) (owners xs) := by rw [selected];exact List.filter_sublist
  have edges : ((picked a xs).map Bridge.edge).toFinset = a.bridges := by
    ext e
    rw [selected,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨b,m,rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp m).2
    intro m
    have in_ : e ∈ (owners xs).map Bridge.edge := by
      rcases Finset.mem_union.mp m with k|k
      · exact List.mem_toFinset.mp (rep.incident k)
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp k
      exact rep.lost p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp in_
    exact ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true m⟩,rfl⟩
  have small := a.small.1
  rw [← edges,List.toFinset_card_of_nodup (rep.single.sublist (sub.map _)),List.length_map] at small
  refine ⟨edges,small,?_,rep.unique.sublist ((sub.flatMap _).map _)⟩
  have fields (b) (m : b ∈ picked a xs) (e : Edge) :
      e ∈ b.entries.map BridgeCode.Saved.pair ↔ ∃ d, a.get b.edge d = some e := by
    obtain ⟨l,r⟩ := rep.fields b (sub.subset m)
    simp [Bridge.entries,Bool.exists_bool,← l,← r,← Option.toList_map,or_comm]
  ext e
  rw [BridgeCode.savedPairs,tape,List.mem_toFinset,List.map_flatMap, List.mem_flatMap,
    Damage.pairs,records,Finset.mem_eraseNone,Finset.mem_image]
  constructor
  · rintro ⟨b,m,hit⟩
    obtain ⟨d,h⟩ := (fields b m e).mp hit
    exact ⟨(b.edge,d),Finset.mem_product.mpr ⟨edges ▸ List.mem_toFinset.mpr
      (List.mem_map_of_mem m),Finset.mem_univ _⟩,h⟩
  rintro ⟨⟨u,d⟩,m,eq⟩
  have mem : u ∈ a.bridges := (Finset.mem_product.mp m).1
  rw [← edges,List.mem_toFinset,List.mem_map] at mem
  obtain ⟨b,k,rfl⟩ := mem
  exact ⟨b,k,(fields b k e).mpr ⟨d,eq⟩⟩

end Removal

open Removal PointerBridgeSearch

def extractBypassesRoutine : CertRefine.Program := .seq 8 (rClear 6) Removal.loop

theorem extractBypassesRoutine_runs {s : Mem} {a : Damage} {xs : List Removal.Site} {z : Word}
    (index : Index a xs) (path : Removal.Path a s.heap (s.reg 11) z xs)
    (nd : (xs.flatMap block).Nodup) (small : xs.length ≤ 24)
    (cur : s.reg 0 = first z xs) (stop : s.reg 10 = z) (nil : s.reg 8 = .nil)
    (live : ∀ e ∈ tape a xs, e.origin.addr ∈ s.heap ∧ e.origin.addr ∉ xs.flatMap block) :
    ∃ t, extractBypassesRoutine.Runs s t 915 s.size ∧
      t.heap.keys = s.heap.keys \ ((picked a xs).map Removal.Bridge.addr).toFinset ∧
      ((picked a xs).map Removal.Bridge.edge).toFinset = a.bridges ∧
      (picked a xs).length ≤ 6 ∧ Saved.Snapshot a t.heap (t.reg 6) (tape a xs) ∧
      (tape a xs).length ≤ 12 ∧
      (∀ i ∉ xs.flatMap block, t.heap.lookup i = s.heap.lookup i) ∧
      ∀ addr C j, PtrChainStored s.heap addr C j →
        (∀ i < C.length, addr i ∉ xs.flatMap block) → PtrChainStored t.heap addr C j := by
  obtain ⟨t,go,keys,same,ls,unique⟩ := Removal.runs (s:=s.put 6 .nil) (xs:=xs) (es:=[])
    (a:=a) (z:=z) (by simpa +decide [Store.put] using path) (by simpa [ids] using nd)
    (by simp +decide [Store.put,cur]) (by simp +decide [Store.put,stop])
    (by simp +decide [Store.put,nil]) (by change (s.put 6 .nil).reg 6 = .nil;simp [Store.put])
  rw [List.append_nil] at ls unique
  obtain ⟨edges,size,pairs,distinct⟩ := index.exact
  have snap : Saved.Snapshot a t.heap (t.reg 6) (tape a xs) := by
    refine ⟨ls,unique,pairs,distinct,?_⟩
    intro e m
    obtain ⟨in_,off⟩ := live e m
    obtain ⟨r,k⟩ := Finmap.mem_iff.mp in_
    refine ⟨Finmap.mem_of_lookup_eq_some ((same _ off).trans k),?_⟩
    intro mem
    obtain ⟨f,fm,eq⟩ := List.mem_map.mp mem
    obtain ⟨b,bm,hit⟩ := List.mem_flatMap.mp fm
    obtain ⟨x,xm,pickEq⟩ := List.mem_filterMap.mp bm
    have own : x.owner = some b := (Option.filter_eq_some_iff.mp pickEq).1
    exact off (List.mem_flatMap.mpr ⟨x,List.mem_reverse.mp xm,by
      have h : e.origin.addr ∈ ids b.entries := List.mem_map.mpr ⟨f,hit,eq⟩
      simp [block,own,h]⟩)
  exact ⟨t,(Routine.seq_runs 8 (rClear_runs s 6) go).mono (by omega) (max_le le_rfl le_rfl),
    keys,edges,size,snap,snap.bound.2,same,fun _ _ _ chain away =>
      ⟨chain.toLayout,fun i hi => (same _ (away i hi)).trans (chain.nodeRow i hi)⟩⟩

end DCH.Unified.Merger.GuardWindowBridge
