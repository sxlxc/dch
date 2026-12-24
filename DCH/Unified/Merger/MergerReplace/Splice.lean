module

public import DCH.Unified.Merger.MergerReplace.Unlink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Splice

def stage : Step 16 10 := .seq (.copy 0 11) (.copy 1 0)

def routine (side : Bool) (field : Fin 10) : CertRefine.Program :=
  .seq 8 (stage.toRoutine 8) (.seq 8 (allocChainFromPacketRoutine (Seed.label side))
    (.seq 8 ((unlink field).toRoutine 8) connect))

/-- The two retired rows are absent from the new heap. Only the incoming
link changes in the old allocation. On the fresh segment only the last
successor changes from the packet loader's initial layout. -/
structure Result (d : Directory) (side : Bool) (L : List Point) (c : Cut)
    (h f g : Rows 10) (xs : List Cell) (t : Mem) : Prop where
  heap : t.heap = g ∪ c.after h xs ∪ f
  sep : (g ∪ c.after h xs).Disjoint f
  fresh : g.Disjoint h
  links : Linked g (c.old 1) xs
  allocation : ∃ raw, ChainRep d (Seed.label side) L xs raw ∧ g.keys = raw.keys ∧
    (∀ i r, raw.lookup i = some r → ∃ v, g.lookup i = some v ∧
      ∀ j : Fin 10, j ≠ 1 → v j = r j)
  released : c.victim ∉ t.heap ∧ c.cache ∉ t.heap

variable {s : Mem} {d : Directory} {U : Finset Point} {L : List Point} {ads : List ℕ}
    {c : Cut} {h f : Rows 10}

theorem routine_runs (side : Bool) (a : c.Stored h)
    (heap : s.heap = h ∪ f) (dis : h.Disjoint f) (dir : DirStored10 d f U)
    (sub : ∀ p ∈ L, p ∈ U) (pkt : Packet10 d f (s.reg 1) L ads)
    (ptr : s.reg 0 = .ptr c.victim) (prev : s.reg 10 = .ptr c.parent) :
    ∃ t g xs, (routine side c.field).Runs s t (46*L.length+31) (s.size+2*L.length) ∧
      t.reg 9 = s.reg 9 ∧ Result d side L c h f g xs t := by
  let u := (s.put 11 (.ptr c.victim)).put 0 (s.reg 1)
  have enter : (stage.toRoutine 8).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp +decide [stage,Step.exec,ptr,u,Store.put])).1
  have eq : u.heap = h ∪ f := heap
  have base : DirStored10 d u.heap U := eq ▸ extendDir dis dir
  have packet : Packet10 d u.heap (u.reg 0) L ads := by
    rw [eq,show u.reg 0 = s.reg 1 by simp [u,Store.put]]
    exact extendPacket dis pkt
  obtain ⟨v,raw,xs,load,hv,dr,head',chain,save⟩ :=
    allocChainFromPacketRoutine_runs u (Seed.label side) base sub packet
  rw [eq,rows_disjoint_union_right] at dr
  rw [eq,swap dr.1] at hv
  obtain ⟨w,pop,hw,cur,nil,keep,next⟩ := unlink_runs a hv
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dr.1,dis⟩) head'
    ((save 10 (by decide)).trans (by simp +decide [u,Store.put,prev]))
    ((save 11 (by decide)).trans (by simp +decide [u,Store.put]))
  have sep : raw.Disjoint (c.after h xs) := fun i m k => dr.1 i m
    (Finmap.mem_keys.mp (a.sub xs (Finmap.mem_keys.mpr k)))
  rw [swap (rows_disjoint_comm sep)] at hw
  obtain ⟨t,g,run,out,df,keys,linked,pres,_,same⟩ := connect_runs hw
    (rows_disjoint_union_right.mpr ⟨sep,dr.2⟩) chain.links cur chain.unique nil
  rw [next] at linked
  rw [← rows_union_assoc] at out
  have gh : g.Disjoint h := fun i m => dr.1 i
    (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr m))
  have af : (c.after h xs).Disjoint f := fun _ m => dis _
    (Finmap.mem_keys.mp (a.sub xs (Finmap.mem_keys.mpr m)))
  have len := congrArg List.length chain.points
  rw [List.length_map] at len
  have sz := load.output_size
  have le := pop.output_size
  have us : u.size = s.size := rfl
  refine ⟨t,g,xs,(Routine.seq_runs 8 enter (Routine.seq_runs 8 load
    (Routine.seq_runs 8 pop run))).mono (by omega) (by omega),
    pres.trans (keep.trans ((save 9 (by decide)).trans (by simp +decide [u,Store.put]))),
    ⟨out,rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp df).2,af⟩,gh,linked,
      ⟨raw,chain,keys,same⟩,?_⟩⟩
  have gone (i) (m : i ∈ h) (e : i = c.victim ∨ i = c.cache) : i ∉ t.heap := by
    rw [out,Finmap.mem_union,Finmap.mem_union]
    rintro ((k|k)|k)
    · exact gh _ k m
    · have z := Finmap.mem_keys.mpr k
      rw [a.after_keys,Finset.mem_erase,Finset.mem_erase] at z
      exact e.elim z.1 z.2.1
    exact dis _ m k
  exact ⟨gone _ (Finmap.mem_of_lookup_eq_some a.victim) (.inl rfl),gone _ a.live (.inr rfl)⟩

end Splice

end DCH.Unified.Merger.MergerReplace
