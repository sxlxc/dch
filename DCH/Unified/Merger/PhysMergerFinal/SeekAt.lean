module
public import DCH.Unified.Merger.PhysMergerFinal.Probe
public import DCH.Unified.Merger.PhysMergerFinal.CrossingSelect
import Mathlib.Tactic

/-! Index the mixed worklist without reading past its end. At the
requested position, retain the address only for a stationary header.
The saved pivot, column tree and patch endpoints all survive. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)

def seekFee := 81

namespace Seek
open Candidate (openCode closedCode)
open FindCrossing (Mem Micro slots)

def test (b : Bool) : Micro := .seqList [
  .read 0 6 4, .const (openCode (!b)) 5, .const (closedCode (!b)) 6,
  .ifEq 4 5 .skip (.ifEq 4 6 .skip (.clear 0))]

def walk (b : Bool) : ℕ → Micro
  | 0 => .ifEq 0 3 .skip (test b)
  | n+1 => .ifEq 0 3 .skip (.seq (.read 0 9 0) (walk b n))

def routine (b : Bool) (i : Fin 24) :=
  (Step.seq (.clear 3) (walk b i.val)).toRoutine 0

def Matches (b : Bool) (z : SiteData) :=
  z.flags = .scalar (openCode (!b)) ∨ z.flags = .scalar (closedCode (!b))

def target (b : Bool) : Option SiteData → Word
  | none => .nil
  | some z => if Matches b z then .ptr z.addr else .nil

variable {b : Bool} {s : Mem} {z : SiteData} {zs : List SiteData}

private theorem test_exec (b : Bool) (work : Worklist s.heap (z :: zs))
    (ptr : s.reg 0 = .ptr z.addr) :
    ∃ t, (test b).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = target b (some z) := by
  obtain ⟨_,_,_,_,_,_,rd,_⟩ := work.1
  let t := ((s.put 4 z.flags).put 5 (.scalar (openCode (!b)))).put 6 (.scalar (closedCode (!b)))
  by_cases one : z.flags = Word.scalar (openCode (!b))
  · refine ⟨t,?_,rfl,rfl,rfl,by simp [target,Matches,one]; exact ptr⟩
    simp +decide [test,Step.seqList,Step.exec,Store.put,t,ptr,rd,siteRow,one]
  by_cases two : z.flags = Word.scalar (closedCode (!b))
  · refine ⟨t,?_,rfl,rfl,rfl,by simp [target,Matches,two]; exact ptr⟩
    simp +decide [test,Step.seqList,Step.exec,Store.put,t,ptr,rd,siteRow,two]
  refine ⟨t.put 0 .nil,?_,rfl,rfl,rfl,by simp [target,Matches,one,two,Store.put]⟩
  simp +decide [test,Step.seqList,Step.exec,Store.put,t,ptr,rd,siteRow,one,two]

private theorem walk_exec (b : Bool) (n : ℕ) (work : Worklist s.heap zs)
    (head : s.reg 0 = front (zs.map SiteData.addr)) (nil : s.reg 3 = .nil) :
    ∃ t, (walk b n).exec s = some t ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = target b zs[n]? := by
  induction n generalizing s zs with
  | zero =>
    cases zs with
    | nil =>
      change s.reg 0 = .nil at head
      exact ⟨s,Step.exec_ifEq_true (head.trans nil.symm) rfl,rfl,rfl,rfl,head⟩
    | cons z zs =>
      change s.reg 0 = .ptr z.addr at head
      obtain ⟨t,go,rest⟩ := test_exec b work head
      exact ⟨t,Step.exec_ifEq_false (by rw [head,nil];simp) go,rest⟩
  | succ n ih =>
    cases zs with
    | nil =>
      change s.reg 0 = .nil at head
      exact ⟨s,Step.exec_ifEq_true (head.trans nil.symm) rfl,rfl,rfl,rfl,by simp [head,target]⟩
    | cons z zs =>
      change s.reg 0 = .ptr z.addr at head
      obtain ⟨_,_,_,_,_,_,rd,_⟩ := work.1
      let u := s.put 0 (front (zs.map SiteData.addr))
      have step : (Step.read 0 9 0).exec s = some u := Step.exec_read _ _ _ head rd
      obtain ⟨t,go,rest⟩ := ih (s:=u) work.2 rfl nil
      exact ⟨t,Step.exec_ifEq_false (by rw [head,nil];simp) (Step.exec_seq step go),rest⟩

private theorem bill (b : Bool) (n : ℕ) :
    (walk b n).cost = 3*n + 10 ∧ (walk b n).allocs = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [walk,Step.cost,Step.allocs,ih.1,ih.2]; omega

theorem runs (b : Bool) (i : Fin 24) (work : Worklist s.heap zs)
    (head : s.reg 0 = front (zs.map SiteData.addr)) :
    ∃ t, (routine b i).Runs s t seekFee s.size ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 0 = target b zs[i.val]? := by
  obtain ⟨t,go,rest⟩ := walk_exec b i.val (s:=s.put 3 .nil) work head rfl
  have ex : (Step.seq (.clear 3) (walk b i.val)).exec s = some t := Step.exec_seq rfl go
  refine ⟨t,(Step.sound _ _ ex).1.mono ?_ ?_,rest⟩
  · rw [Step.cost,(bill b i.val).1]
    change 1 + 1 + (3*i.val + 10) ≤ 81
    omega
  simp [Step.allocs,(bill b i.val).2]

end Seek

def seekAt (b : Bool) (i : Fin 24) : Machine :=
  RegisterMap.program (Seek.routine b i) FindCrossing.slots

namespace Seek
open FindCrossing (slots)

private theorem away (i : Fin 32) (hi : 8 ≤ i.val) (j) : FindCrossing.slots j ≠ high i := by
  apply Fusion.slots_ne
  change j.val ≠ i.val
  omega

theorem bank_runs {s : State} {zs : List SiteData} {vs : List Loc} {phi : ℕ} {o : Heap}
    (b : Bool) (i : Fin 24)
    (work : Worklist s.heap zs) (head : bankRegs s 0 = front (zs.map SiteData.addr))
    (tree : Padded s vs phi o) :
    ∃ y, (seekAt b i).Runs s y seekFee s.size ∧ y.heap = s.heap ∧
      bankRegs y 0 = target b zs[i.val]? ∧ bankRegs y 1 = bankRegs s 1 ∧
      bankRegs y 2 = bankRegs s 2 ∧ Padded y vs phi o ∧
      ∀ i : Fin 32, 8 ≤ i.val → bankRegs y i = bankRegs s i := by
  obtain ⟨v,go,hp,k,c,ptr⟩ := runs b i (s:=RegisterMap.gather slots s) work head
  have run := RegisterMap.runs _ slots s.reg go
  rw [RegisterMap.store_gather] at run
  let y := RegisterMap.store slots s.reg v
  have highKeep (i : Fin 32) (hi : 8 ≤ i.val) : bankRegs y i = bankRegs s i :=
    RegisterMap.outside slots s.reg v.reg (away i hi)
  have lowKeep (i : Fin 32) : (low y).reg i = (low s).reg i :=
    RegisterMap.outside slots s.reg v.reg (i:=port i) (fun _ => (Fusion.separate _ _).symm)
  have atSlot (i : Fin 8) : y.reg (slots i) = v.reg i := RegisterMap.inside ..
  refine ⟨y,run,hp,(atSlot 0).trans ptr,(atSlot 1).trans k,(atSlot 2).trans c,?_,highKeep⟩
  unfold Padded
  rw [lowKeep,lowKeep,lowKeep,highKeep 16 (by decide),highKeep 17 (by decide),
    highKeep 18 (by decide),highKeep 19 (by decide)]
  exact tree

theorem polarity {z : SiteData} {b : Bool} (hit : Matches b z) : z.polarity = !b := by
  have color {x : SiteData} (same : z.flags = x.flags) : z.polarity = x.polarity := by
    have p := congrArg (fun u => DisjointCoreWindow.Cursor.opposite u DisjointCoreWindow.Cursor.evens) same
    simp only [DisjointCoreWindow.Cursor.opposite_flags] at p
    simpa using p
  rcases hit with open_|closed
  · exact color (x:={z with polarity := !b,closed := false,leftUsed := false,rightUsed := false}) open_
  exact color (x:={z with polarity := !b,closed := true,leftUsed := false,rightUsed := false}) closed

end Seek

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
  {w : Work r I J K G u b flip p xs h f s out} {t : CursorMem}

theorem Enclosed.seek_matches (a : Enclosed w t) {z : SiteData} (mem : z ∈ w.sites) :
    Seek.Matches b z ↔ z ∈ stream false w.hist := by
  constructor
  · intro hit
    rcases List.mem_append.mp ((collect w.hist).subset mem) with yes|no
    · exact yes
    obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
    rw [order.reverse] at no
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp no
    have side : q.polarity = b := (e.toSlab.archive mq).2.2
    exact ((Bool.not_eq_self b).mp ((Seek.polarity hit).symm.trans side)).elim
  intro yes
  have flags := (a.stationary yes).flags
  cases cl : z.closed
  · left
    rw [SiteData.flags,cl]
    exact congrArg Prod.snd flags
  right
  rw [SiteData.flags,cl]
  exact congrArg Prod.fst flags

theorem Enclosed.seekAt_runs (a : Enclosed w t) (i : Fin 24) :
    ∃ y, (seekAt b i).Runs (crossingBank w t) y seekFee (copied t w.a.pivot).size ∧
      y.heap = (copied t w.a.pivot).heap ∧ bankRegs y 15 = .nil ∧
      ((bankRegs y 0 = .nil ∧ ∀ z, w.sites[i.val]? = some z → z ∉ stream false w.hist) ∨
        ∃ z, w.sites[i.val]? = some z ∧ z ∈ stream false w.hist ∧ ProbeArgs w t z y) := by
  have work := Fusion.Worklist_mono a.writes.queue (copied_contains t w.a.pivot)
  have head : bankRegs (crossingBank w t) 0 = front w.addresses := by
    simp (disch := first | apply Fusion.slots_ne;decide)
      only [crossingBank,bankRegs,Fusion.reg_saved,Store.put,high,Function.update_self,
        Function.update_of_ne]
  obtain ⟨y,go,hp,ptr,k,c,tree,keep⟩ := Seek.bank_runs b i work head (w.crossing_tree t)
  obtain ⟨key,copy,lo,hi,nil⟩ := w.crossing_args t
  have zero := (keep 15 (by decide)).trans nil
  refine ⟨y,go,hp,zero,?_⟩
  cases eq : w.sites[i.val]? with
  | none =>
    rw [eq] at ptr
    exact .inl ⟨ptr,by simp⟩
  | some z =>
    have ok := a.seek_matches (List.mem_of_getElem? eq)
    rw [eq,Seek.target] at ptr
    by_cases hit : Seek.Matches b z
    · rw [ite_eq_left hit] at ptr
      exact .inr ⟨z,rfl,ok.mp hit,hp,ptr,k.trans key,c.trans copy,
        (keep 12 (by decide)).trans lo,(keep 13 (by decide)).trans hi,zero,tree⟩
    rw [ite_eq_right hit] at ptr
    exact .inl ⟨ptr,by simpa using mt ok.mpr hit⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
