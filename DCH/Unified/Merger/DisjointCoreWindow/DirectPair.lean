module
public import DCH.Unified.Merger.DisjointCoreWindow.LiveWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PointerBridgeSearch

def ownerPort (j : Fin 6) : Fin 35 := ⟨6+j.val,by omega⟩
def headerPort (j : Fin 6) : Fin 35 := ⟨24+j.val,by omega⟩

def OwnerInput (x : Data) (w : Word) : Prop :=
  w = .nil ∨ ∃ o ∈ owners x, w = .ptr o.addr

def OwnerHeader (x : Data) (w z : Word) : Prop :=
  (w = .nil ∧ z = .nil) ∨
  ∃ s ∈ x.both, ∃ o ∈ s.owner, w = .ptr o.addr ∧ z = .ptr s.addr

def loadPair (j : Fin 6) : Step 35 10 :=
  .seqList [.read (ownerPort j) 2 3,.read (ownerPort j) 3 4,.read (ownerPort j) 5 (headerPort j)]

def directPair (j : Fin 6) : Routine 35 10 :=
  ifEq (ownerPort j) 5 ((Step.clear (headerPort j)).toRoutine 5)
    (.seq 5 ((loadPair j).toRoutine 5)
      (.seq 5 (rWrite 3 (bypassField false) 5) (rWrite 4 (bypassField true) 5)))

def Stable (s t : Wide) (js : List (Fin 6)) : Prop :=
  ∀ k, k ≠ 3 → k ≠ 4 → (∀ j ∈ js, k ≠ headerPort j) → t.reg k = s.reg k

structure Disconnected (x y : Data) (ws : List Word) : Prop where
  same : y = {x with jump := y.jump}
  sub : ∀ b i d k, y.jump b i d = some k → x.jump b i d = some k
  clear : ∀ o ∈ owners x, Word.ptr o.addr ∈ ws → ClearedPair x y o

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {I : Inputs} {K : Finset Point} {u : Name} {s : Wide}

theorem directPair_runs (a : LiveGraph x r h g tab) (l : Logical x I K u)
    (sp : Split s.heap g f) (nil : s.reg 5 = .nil) (j : Fin 6)
    (arg : OwnerInput x (s.reg (ownerPort j))) :
    ∃ t h' g' y, (directPair j).Runs s t 10 s.size ∧ Split t.heap g' f ∧ g'.keys = g.keys ∧
      LiveGraph y r h' g' tab ∧ Logical y I K u ∧ Stable s t [j] ∧
      OwnerHeader x (s.reg (ownerPort j)) (t.reg (headerPort j)) ∧
      Disconnected x y [s.reg (ownerPort j)] := by
  rcases arg with absent|⟨o,m,ptr⟩
  · have eq := absent.trans nil.symm
    have run : ((Step.clear (headerPort j)).toRoutine 5).Runs s (s.put (headerPort j) .nil) 1 s.size :=
      (Step.sound _ _ rfl).1
    refine ⟨_,h,g,x,(ifEq_true eq run).mono (by decide) (by simp),sp,rfl,a,l,?_,
      .inl ⟨absent,Function.update_self ..⟩,rfl,fun _ _ _ _ e => e,?_⟩
    · exact fun k _ _ away => Function.update_of_ne (away j List.mem_cons_self) ..
    simp [absent]
  obtain ⟨z,n,own⟩ := List.mem_filterMap.mp m
  obtain ⟨_,rd,both⟩ := liveOwner a n own
  obtain ⟨i,hi,li,ei⟩ := locate_node a.graph (both false)
  obtain ⟨k,hk,lk,ek⟩ := locate_node a.graph (both true)
  let v := ((s.put 3 (.ptr o.leftSrc.node)).put 4 (.ptr o.rightSrc.node)).put
    (headerPort j) (.ptr z.addr)
  have ev : (loadPair j).exec s = some v := by
    have e : ownerPort j ≠ 3 := by simp [ownerPort,Fin.ext_iff];omega
    have d : ownerPort j ≠ 4 := by simp [ownerPort,Fin.ext_iff];omega
    simp [loadPair,Step.seqList,Step.exec,Store.put,ptr,sp.read rd,ownerRow,v,e,d]
  have load : ((loadPair j).toRoutine 5).Runs s v 5 s.size := (Step.sound _ _ ev).1
  have zero : v.reg 5 = .nil := by
    have ne : (5 : Fin 35) ≠ headerPort j := by simp [headerPort,Fin.ext_iff];omega
    simp +decide [v,Store.put,ne,nil]
  obtain ⟨w,_,_,one,rw',part,keys,live,logic⟩ :=
    liveClearSlot_runs (s:=v) a l sp hi false 3 5 (by rw [ei];fin_cases j <;> rfl) zero
  have right : w.reg 4 = .ptr (addr (cutSource x o false i) (o.src true).side k) := by
    rw [rw'];apply Eq.trans _ (congrArg Word.ptr ek.symm);fin_cases j <;> rfl
  obtain ⟨t,h',g',two,rt,split,dom,last,out⟩ :=
    liveClearSlot_runs live logic part (b:=(o.src true).side) (i:=k) hk true 4 5 right
      (by rw [rw'];exact zero)
  have go := Routine.seq_runs 5 load (Routine.seq_runs 5 one two)
  have ne : s.reg (ownerPort j) ≠ s.reg 5 := by simp [ptr,nil]
  have regs := rt.trans rw'
  refine ⟨t,h',g',cutPair x o i k,(ifEq_false ne go).mono le_rfl
    (max_le le_rfl (max_le le_rfl (max_le le_rfl one.output_size))),split,dom.trans keys,last,out,?_,
    .inr ⟨z,n,o,own,ptr,?_⟩,rfl,fun _ _ _ _ hit => cutSource_subset (cutSource_subset hit),?_⟩
  · intro q h₁ h₂ away
    rw [regs];simp [v,Store.put,h₁,h₂,away j List.mem_cons_self]
  · rw [regs];exact Function.update_self ..
  intro p mp e
  have eq := Word.ptr.inj ((List.mem_singleton.mp e).trans ptr)
  obtain rfl := owner_injective a.graph l mp m eq
  intro b j d q hit
  have prior := cutSource_subset hit
  refine ⟨cutSource_subset prior,?_⟩
  cases d
  · exact cutSource_no_target a.graph l mp li prior
  exact cutSource_no_target live.graph logic mp lk hit

end DCH.Unified.Merger.DisjointCoreWindow
