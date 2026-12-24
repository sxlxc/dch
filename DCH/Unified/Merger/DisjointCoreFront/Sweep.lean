module
public import DCH.Unified.Merger.DisjointCoreFront.Damage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {x y w : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {z : SiteData} {zs : List SiteData} {s : Wide}

structure Sweep (x y : Data) (zs : List SiteData) : Prop where
  same : y = {x with jump := y.jump}
  sub : ∀ b i d j, y.jump b i d = some j → x.jump b i d = some j
  cleared : ∀ z ∈ zs, ∀ o ∈ z.owner, ClearedPair x y o

theorem Sweep.cons (one : Sweep x y [z]) (more : Sweep y w zs) : Sweep x w (z::zs) := by
  have lanes := congrArg Data.lane one.same
  change y.lane = x.lane at lanes
  refine ⟨more.same.trans ?_,fun b i d j hit => one.sub _ _ _ _ (more.sub b i d j hit),?_⟩
  · exact congrArg (fun a : Data => {a with jump := w.jump}) one.same
  intro v m o n b i d j hit
  have prev := more.sub b i d j hit
  refine ⟨one.sub _ _ _ _ prev,?_⟩
  rcases List.mem_cons.mp m with rfl|tail
  · exact (one.cleared _ List.mem_cons_self o n b i d j prev).2
  rw [← lanes]
  exact (more.cleared v tail o n b i d j hit).2

theorem Sweep.no_target {b : Bool} {k : ℕ} (done_ : Sweep x y zs) (l : Logical x I H u)
    (cover : ∀ o ∈ owners x, ∀ d, (x.lane b)[k]? = some (o.dst d) →
      o ∈ zs.filterMap SiteData.owner) : ∀ i d, y.jump b i d ≠ some k := by
  apply no_incoming l (done_.sub b) _ cover
  intro o m
  obtain ⟨v,n,eq⟩ := List.mem_filterMap.mp m
  exact done_.cleared v n o eq

def inspectOwner : Step 35 10 := .seqList [.read 0 5 5,.clear 8]

def clearIfPresent : Routine 35 10 :=
  .seq 8 (inspectOwner.toRoutine 8) (ifEq 5 8 (.skip _ _) clearOwner)

theorem clearIfPresent_runs (g : Graph x r h) (l : Logical x I H u) (part : Split s.heap h f)
    (m : z ∈ x.both) (cur : s.reg 0 = .ptr z.addr) :
    ∃ t k y, clearIfPresent.Runs s t 16 s.size ∧ t.reg 0 = s.reg 0 ∧
      t.reg 1 = s.reg 1 ∧ bank t = bank s ∧ Split t.heap k f ∧ k.keys = h.keys ∧
      Graph y r k ∧ Logical y I H u ∧ Sweep x y [z] := by
  have pos : ∃ b, z ∈ x.archive b := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨b,n⟩ := pos
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp n
  have lk := ((g.resident b).rows i hi).1
  rw [e] at lk
  let v := (s.put 5 (optPtr (z.owner.map OwnerRec.addr))).put 8 .nil
  have ev : inspectOwner.exec s = some v := by
    simp +decide [inspectOwner,Step.seqList,Step.exec,Store.put,cur,part.read lk,siteRow,v]
  have first : (inspectOwner.toRoutine 8).Runs s v 3 s.size := (Step.sound _ _ ev).1
  have keep : bank v = bank s := by funext i;fin_cases i <;> rfl
  have sz : v.size = s.size := rfl
  cases eq : z.owner with
  | none =>
    have zero : v.reg 5 = v.reg 8 := by change optPtr _ = .nil;rw [eq];rfl
    refine ⟨v,h,x,(Routine.seq_runs 8 first (ifEq_true zero (Routine.skip_runs v))).mono
      (by decide) (by simp [sz]),rfl,rfl,keep,part,rfl,g,l,rfl,fun _ _ _ _ e => e,?_⟩
    simp [eq]
  | some o =>
    have ne : v.reg 5 ≠ v.reg 8 := by change optPtr _ ≠ .nil;rw [eq];simp [optPtr]
    obtain ⟨t,k,i,j,go,a,c,save,sp,keys,graph,logic,done_⟩ :=
      clearOwner_runs (s:=v) g l part m eq cur
    refine ⟨t,k,_,(Routine.seq_runs 8 first (ifEq_false ne go)).mono le_rfl
      (by simp [sz]),a,c,save.trans keep,sp,keys,graph,logic,rfl,
      fun _ _ _ _ hit => cutSource_subset (cutSource_subset hit),?_⟩
    simpa [eq] using done_

end DCH.Unified.Merger.DisjointCoreFront
