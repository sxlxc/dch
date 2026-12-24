module
public import DCH.Unified.Merger.Splitter.OpenExtend
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

/-- Read the item into caller registers before releasing it. A nil finger
returns two nil words, distinguishable even for a nil payload. -/
def readEnd (d : Fin 32) : Micro :=
  .ifEq d 27 (.seq (.clear 29) (.clear 30))
    (.seq (.read d lowField 29) (.read d payloadField 30))

def minimumRoutine := (readEnd 24).toRoutine 27
def maximumRoutine := (readEnd 25).toRoutine 27

def keyWord (i : Option Item) := (i.map fun x => Word.scalar x.key).getD .nil
def payWord (i : Option Item) := (i.map Item.payload).getD .nil

variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}

theorem readEnd_exec (a : OpenTreeRep s xs p h f) {d : Fin 32} (d29 : d ≠ 29)
    {i : Option Item} (ptr : s.reg d = optPtr (i.map Item.addr))
    (mem : ∀ x, i = some x → x ∈ xs) :
    (readEnd d).exec s = some ((s.put 29 (keyWord i)).put 30 (payWord i)) := by
  cases i with
  | none => simp [readEnd,Step.exec,ptr,a.null,optPtr,keyWord,payWord]
  | some x =>
    obtain ⟨row,lk,k,v⟩ := a.lookup (mem x rfl)
    simp [readEnd,Step.exec,ptr,a.null,optPtr,keyWord,payWord,lk,k,v,Store.put,
      Function.update_of_ne d29]

theorem minimumRoutine_runs (a : OpenTreeRep s xs p h f) :
    minimumRoutine.Runs s ((s.put 29 (keyWord xs.head?)).put 30 (payWord xs.head?)) 4 s.size :=
  (Step.sound _ _ (readEnd_exec a (by decide : (24 : Fin 32) ≠ 29)
    (i:=xs.head?) a.left (fun _ e => List.mem_of_mem_head? e))).1

theorem maximumRoutine_runs (a : OpenTreeRep s xs p h f) :
    maximumRoutine.Runs s ((s.put 29 (keyWord xs.getLast?)).put 30 (payWord xs.getLast?)) 4 s.size :=
  (Step.sound _ _ (readEnd_exec a (by decide : (25 : Fin 32) ≠ 29)
    (i:=xs.getLast?) a.right (fun _ e => List.mem_of_mem_getLast? e))).1

def deletePrep (d : Fin 32) (link : Fields) : Micro :=
  .seqList [.copy d 1,.read 1 lowField 29,.read 1 payloadField 30,
    .ifEq 26 28 (.seq (.clear 24) (.clear 25)) (.read 1 link d)]

def decrement : Code := Assignment.routine (.arithmetic .sub 26 28 26) 10

def eraseEnd (d : Fin 32) (link : Fields) : Code :=
  Routine.branch (.equal 0 27) ((readEnd d).toRoutine 27)
    (Routine.seq 27 ((deletePrep d link).toRoutine 27)
      (Routine.seq 27 (deleteItemRoutine.bank 8) decrement))

def deleteMinRoutine := eraseEnd 24 nextField
def deleteMaxRoutine := eraseEnd 25 prevField

structure PreparedEnd (s u : Mem) (i : Item) (ys : List Item) : Prop where
  heap : u.heap = s.heap
  root : u.reg 0 = s.reg 0
  item : u.reg 1 = .ptr i.addr
  first : u.reg 24 = firstPtr ys
  last : u.reg 25 = lastPtr ys
  count : u.reg 26 = .scalar ↑(ys.length+1)
  nil : u.reg 27 = .nil
  unit : u.reg 28 = .scalar 1
  key : u.reg 29 = .scalar i.key
  pay : u.reg 30 = i.payload

private theorem nextLink {i : Item} (a : OpenTreeRep s (i :: xs) p h f) {row}
    (lk : s.heap.lookup i.addr = some row) : row nextField = firstPtr xs := by
  obtain ⟨r,k,_,n⟩ := a.links 0 (by simp)
  have : r = row := Option.some.inj (k.symm.trans lk)
  subst r
  cases xs <;> exact n

private theorem prevLink {i : Item} (a : OpenTreeRep s (xs ++ [i]) p h f) (ne : xs ≠ []) {row}
    (lk : s.heap.lookup i.addr = some row) : row prevField = lastPtr xs := by
  obtain ⟨r,k,b,_⟩ := a.links xs.length (by simp)
  have eq : ((xs ++ [i]).map Item.addr)[xs.length]'(by simp) = i.addr := by
    rw [List.getElem_map,List.getElem_append_right le_rfl]
    simp
  rw [eq] at k
  obtain rfl := Option.some.inj (k.symm.trans lk)
  rw [b,List.map_append,List.getElem?_append_left (by simp;have := List.length_pos_of_ne_nil ne;omega)]
  simp [lastPtr,List.getLast?_eq_getElem?]

private theorem eraseLive {i : Item} {pre suf : List Item} {d : Fin 32} {l : Fields}
    (a : OpenTreeRep s (pre ++ [i] ++ suf) p h f) {u : Mem}
    (prep : (deletePrep d l).exec s = some u) (ok : PreparedEnd s u i (pre ++ suf)) :
    ∃ t q g w, (eraseEnd d l).Runs s t w s.size ∧ OpenTreeRep t (pre ++ suf) q g f ∧
      t.reg 29 = .scalar i.key ∧ t.reg 30 = i.payload ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  obtain ⟨r,_,_,root,_,_,m,_⟩ := a.tree (by simp)
  have test : (Comparison.equal 0 27).target s = some false := by
    simp [Comparison.target,root,a.null]
  obtain ⟨t,w,run,sz,empty,live⟩ := deleteItemRoutine_runs
    (s:=u.base (R:=24) (K:=8)) m (ok.heap.trans a.heap) a.disj (ok.root.trans root) ok.item
  obtain ⟨y,br,hy,ry,_,keep⟩ := bank24 (s:=u) run
  have out : ∃ q g, OpenShape (y.reg 0) (pre ++ suf) q g ∧ y.heap = g ∪ f ∧
      g.Disjoint f ∧ w+C_pot_del*q ≤ C_pot_del*p+C_del := by
    by_cases e : pre ++ suf = []
    · obtain ⟨hh,rr,cost⟩ := empty e
      rw [ry,rr,e,hy,hh]
      exact ⟨0,∅,.empty,by simp,fun _ hj _ => Finmap.notMem_empty hj,by omega⟩
    obtain ⟨g,r',q,hh,hd,rr,model,fee,_⟩ := live e
    rw [ry,rr]
    exact ⟨q,g,.live model,hy.trans hh,hd,fee⟩
  obtain ⟨q,g,shape,heap,disj,fee⟩ := out
  let z := y.put 26 (.scalar (pre ++ suf).length)
  have dec : decrement.Runs y z 1 y.size := by
    apply Assignment.runs
    simp [Assignment.eval,keep 26 (by decide),keep 28 (by decide),ok.count,ok.unit,Arithmetic.eval,z]
  have pr : ((deletePrep d l).toRoutine 27).Runs s u 10 s.size :=
    (Step.sound _ _ prep).1
  have us : u.size = s.size := by rw [Store.size,ok.heap];rfl
  have ys : y.size ≤ s.size := by rw [Store.size,hy,←us];exact sz
  refine ⟨z,q,g,10+1+(w+1+1)+1,?_,?_,?_,?_,by omega⟩
  · unfold eraseEnd
    refine (Routine.branch_runs test (Routine.seq_runs 27 pr (Routine.seq_runs 27 br dec))).mono le_rfl ?_
    change max s.size (max s.size (max u.size y.size)) ≤ s.size
    omega
  · refine ⟨?_,heap,disj,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [z,Store.put,shape,keep 24 (by decide),keep 25 (by decide),keep 27 (by decide),
        keep 28 (by decide),ok.first,ok.last,ok.nil,ok.unit]
  · simp +decide [z,Store.put,keep 29 (by decide),ok.key]
  · simp +decide [z,Store.put,keep 30 (by decide),ok.pay]

theorem eraseEmpty {d : Fin 32} {l : Fields} (a : OpenTreeRep s [] p h f)
    (hd : s.reg d = .nil) :
    ∃ t q g w, (eraseEnd d l).Runs s t w s.size ∧ OpenTreeRep t [] q g f ∧
      t.reg 29 = .nil ∧ t.reg 30 = .nil ∧ w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  let t := (s.put 29 .nil).put 30 .nil
  have test : (Comparison.equal 0 27).target s = some true := by
    simp [Comparison.target,(emptyInv a).1,a.null]
  have rd : ((readEnd d).toRoutine 27).Runs s t 4 s.size :=
    (Step.sound _ _ (by simp [readEnd,Step.exec,hd,a.null,t])).1
  unfold eraseEnd
  refine ⟨t,p,h,5,(Routine.branch_runs test rd).mono le_rfl (by simp),?_,?_,?_,by omega⟩
  · refine ⟨?_,a.heap,a.disj,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [t,Store.put,a.shape,a.left,a.right,a.count,a.null,a.unit]
  · simp +decide [t,Store.put]
  · simp [t,Store.put]

theorem deleteMinRoutine_runs (a : OpenTreeRep s xs p h f) :
    ∃ t q g w, deleteMinRoutine.Runs s t w s.size ∧ OpenTreeRep t xs.tail q g f ∧
      t.reg 29 = keyWord xs.head? ∧ t.reg 30 = payWord xs.head? ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  by_cases e : xs = []
  · subst xs
    exact eraseEmpty (d:=24) (l:=nextField) a a.left
  obtain ⟨i,ys,rfl⟩ : ∃ i ys, xs = i :: ys := by
    cases xs with | nil => contradiction | cons i ys => exact ⟨i,ys,rfl⟩
  have finger : s.reg 24 = .ptr i.addr := by
    rw [a.left,firstPtr];rfl
  obtain ⟨row,lk,k,v⟩ := a.lookup (show i ∈ i :: ys by simp)
  let z := ((s.put 1 (.ptr i.addr)).put 29 (.scalar i.key)).put 30 i.payload
  have pre : ∃ u, (deletePrep 24 nextField).exec s = some u ∧ PreparedEnd s u i ys := by
    by_cases one : ys = []
    · subst ys
      refine ⟨(z.put 24 .nil).put 25 .nil,?_,?_⟩
      · simp +decide [deletePrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,a.count,a.unit,z]
      · constructor <;> simp +decide [z,Store.put,firstPtr,lastPtr,optPtr,a.count,a.null,a.unit]
    have two : s.reg 26 ≠ s.reg 28 := by
      rw [a.count,a.unit]
      simp [one]
    have move := nextLink a lk
    refine ⟨z.put 24 (row nextField),?_,?_⟩
    · simp +decide [deletePrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,two,z]
    · constructor <;> simp +decide [z,Store.put,move,a.count,a.null,a.unit,a.right]
      cases ys with | nil => contradiction | cons j js => rfl
  obtain ⟨u,ex,ok⟩ := pre
  exact eraseLive (pre:=[]) (suf:=ys) a ex ok

theorem deleteMaxRoutine_runs (a : OpenTreeRep s xs p h f) :
    ∃ t q g w, deleteMaxRoutine.Runs s t w s.size ∧ OpenTreeRep t xs.dropLast q g f ∧
      t.reg 29 = keyWord xs.getLast? ∧ t.reg 30 = payWord xs.getLast? ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  by_cases e : xs = []
  · subst xs
    exact eraseEmpty (d:=25) (l:=prevField) a a.right
  obtain ⟨ys,i,rfl⟩ : ∃ ys i, xs = ys ++ [i] := by
    exact ⟨xs.dropLast,xs.getLast e,(List.dropLast_append_getLast e).symm⟩
  have finger : s.reg 25 = .ptr i.addr := by
    rw [a.right,lastPtr,List.getLast?_append];simp [optPtr]
  obtain ⟨row,lk,k,v⟩ := a.lookup (show i ∈ ys ++ [i] by simp)
  let z := ((s.put 1 (.ptr i.addr)).put 29 (.scalar i.key)).put 30 i.payload
  have pre : ∃ u, (deletePrep 25 prevField).exec s = some u ∧ PreparedEnd s u i ys := by
    by_cases one : ys = []
    · subst ys
      refine ⟨(z.put 24 .nil).put 25 .nil,?_,?_⟩
      · simp +decide [deletePrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,a.count,a.unit,z]
      · constructor <;> simp +decide [z,Store.put,firstPtr,lastPtr,optPtr,a.count,a.null,a.unit]
    have two : s.reg 26 ≠ s.reg 28 := by
      rw [a.count,a.unit]
      simp [one]
    have move := prevLink a one lk
    refine ⟨z.put 25 (row prevField),?_,?_⟩
    · simp +decide [deletePrep,Step.seqList,Step.exec,Store.put,finger,lk,k,v,two,z]
    · constructor <;> simp +decide [z,Store.put,move,a.count,a.null,a.unit,a.left]
      cases ys with | nil => contradiction | cons j js => rfl
  obtain ⟨u,ex,ok⟩ := pre
  simpa [deleteMaxRoutine,keyWord,payWord] using
    eraseLive (pre:=ys) (suf:=[]) (by simpa using a) ex
      (show PreparedEnd s u i (ys ++ []) from by simpa using ok)

end DCH.Unified.Merger.Splitter
