module
public import DCH.Unified.Merger.DisjointCoreFront.OwnerLinks
public import DCH.Unified.Merger.DisjointCoreFront.Owner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TaggedBridgeSearch PointerBridgeSearch InitLane
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {o : OwnerRec} {z : SiteData} {s : Wide}

def loadSources : Step 35 10 :=
  .seqList [.read 0 5 5,.read 5 2 3,.read 5 3 4,.clear 8]

def clearOwner : Routine 35 10 :=
  .seq 8 (loadSources.toRoutine 8)
    (.seq 8 (rWrite 3 (bypassField false) 8) (rWrite 4 (bypassField true) 8))

def cutPair (x : Data) (o : OwnerRec) (i j : ℕ) :=
  cutSource (cutSource x o false i) o true j

def ClearedPair (x y : Data) (o : OwnerRec) : Prop :=
  ∀ b i d j, y.jump b i d = some j →
    x.jump b i d = some j ∧ (x.lane b)[j]? ≠ some (o.dst d)

theorem clearOwner_runs (g : Graph x r h) (l : Logical x I H u) (part : Split s.heap h f)
    (m : z ∈ x.both) (own : z.owner = some o) (cur : s.reg 0 = .ptr z.addr) :
    ∃ t w i j, let y := cutPair x o i j
      clearOwner.Runs s t 11 s.size ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ bank t = bank s ∧
      Split t.heap w f ∧ w.keys = h.keys ∧ Graph y r w ∧ Logical y I H u ∧ ClearedPair x y o := by
  obtain ⟨⟨p,q,hz⟩,ho,both⟩ := owner_access g m own
  obtain ⟨i,hi,li,ei⟩ := locate_node g (both false)
  obtain ⟨j,hj,lj,ej⟩ := locate_node g (both true)
  have field : (siteRow z p q) 5 = .ptr o.addr := by
    change optPtr (z.owner.map OwnerRec.addr) = _
    rw [own];rfl
  let v := (((s.put 5 (.ptr o.addr)).put 3 (.ptr o.leftSrc.node)).put 4
    (.ptr o.rightSrc.node)).put 8 .nil
  have ev : loadSources.exec s = some v := by
    simp +decide [loadSources,Step.seqList,Step.exec,Store.put,cur,part.read hz,field,
      part.read ho,ownerRow,v]
  have load : (loadSources.toRoutine 8).Runs s v 7 s.size := (Step.sound _ _ ev).1
  obtain ⟨a,k,one,ra,sp,keys,first,logic,_⟩ :=
    clearSlot_runs (s:=v) g l part hi false 3 8 (by rw [ei];rfl) rfl
  have right : a.reg 4 = .ptr (addr (cutSource x o false i) (o.src true).side j) := by
    rw [ra];exact congrArg Word.ptr ej.symm
  obtain ⟨t,w,two,rt,split,dom,last,out,_⟩ :=
    clearSlot_runs first logic sp (b:=(o.src true).side) (i:=j) hj true 4 8 right (by rw [ra];rfl)
  have sz : a.size ≤ s.size := one.output_size
  refine ⟨t,w,i,j,(Routine.seq_runs 8 load (Routine.seq_runs 8 one two)).mono le_rfl
    (max_le le_rfl (max_le le_rfl sz)),?_,?_,?_,split,dom.trans keys,last,out,?_⟩
  · rw [rt,ra];rfl
  · rw [rt,ra];rfl
  · funext n
    change t.reg (Fin.natAdd 16 n) = s.reg (Fin.natAdd 16 n)
    rw [rt,ra]
    fin_cases n <;> rfl
  have member : o ∈ owners x := List.mem_filterMap.mpr ⟨z,m,own⟩
  intro b k d n hit
  have prior := cutSource_subset hit
  refine ⟨cutSource_subset prior,?_⟩
  cases d
  · exact cutSource_no_target g l member li prior
  exact cutSource_no_target first logic member lj hit

end DCH.Unified.Merger.DisjointCoreFront
