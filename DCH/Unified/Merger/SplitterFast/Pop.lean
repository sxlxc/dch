module
public import DCH.Unified.Merger.SplitterFast.GrowRight
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}

def popPrep (d : Fin 32) (link : Fields) : Micro :=
  .seqList [.copy d 1,.read 1 lowField 29,.read 1 payloadField 30,
    .ifEq 24 25 (.seq (.clear 24) (.clear 25)) (.read 1 link d)]


def popEnd (d : Fin 32) (link : Fields) : Code :=
  Routine.branch (.equal 0 27) ((readEnd d).toRoutine 27)
    (Routine.seq 27 ((popPrep d link).toRoutine 27)
      (deleteItemRoutine.bank 8))

def popMin := popEnd 24 nextField
def popMax := popEnd 25 prevField

structure Prepared (s u : Mem) (i : Item) (ys : List Item) : Prop where
  heap : u.heap = s.heap
  root : u.reg 0 = s.reg 0
  item : u.reg 1 = .ptr i.addr
  first : u.reg 24 = firstPtr ys
  last : u.reg 25 = lastPtr ys
  nil : u.reg 27 = .nil
  unit : u.reg 28 = .scalar 1
  key : u.reg 29 = .scalar i.key
  pay : u.reg 30 = i.payload

theorem nextLink {i : Item} (a : Ready s (i :: xs) p h f) {row}
    (lk : s.heap.lookup i.addr = some row) : row nextField = firstPtr xs := by
  obtain ⟨r,k,_,n⟩ := a.links 0 (by simp)
  have : r = row := Option.some.inj (k.symm.trans lk)
  subst r
  cases xs <;> exact n

theorem prevLink {i : Item} (a : Ready s (xs ++ [i]) p h f) (ne : xs ≠ []) {row}
    (lk : s.heap.lookup i.addr = some row) : row prevField = lastPtr xs := by
  obtain ⟨r,k,b,_⟩ := a.links xs.length (by simp)
  have eq : ((xs ++ [i]).map Item.addr)[xs.length]'(by simp) = i.addr := by
    rw [List.getElem_map,List.getElem_append_right le_rfl]
    simp
  rw [eq] at k
  obtain rfl := Option.some.inj (k.symm.trans lk)
  rw [b,List.map_append,List.getElem?_append_left (by simp;have := List.length_pos_of_ne_nil ne;omega)]
  simp [lastPtr,List.getLast?_eq_getElem?]

theorem popLive {i : Item} {pre suf : List Item} {d : Fin 32} {l : Fields}
    (a : Ready s (pre ++ [i] ++ suf) p h f) {u : Mem}
    (prep : (popPrep d l).exec s = some u) (ok : Prepared s u i (pre ++ suf)) :
    ∃ t q g w, (popEnd d l).Runs s t w s.size ∧ Ready t (pre ++ suf) q g f ∧
      t.reg 29 = .scalar i.key ∧ t.reg 30 = i.payload ∧
      w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  obtain ⟨r,_,_,root,_,_,m,_⟩ := a.tree (by simp)
  have test : (Comparison.equal 0 27).target s = some false := by
    simp [Comparison.target,root,a.null]
  obtain ⟨t,w,run,_,empty,live⟩ := deleteItemRoutine_runs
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
  let z := y
  have pr : ((popPrep d l).toRoutine 27).Runs s u 10 s.size :=
    (Step.sound _ _ prep).1
  have us : u.size = s.size := by rw [Store.size,ok.heap];rfl
  refine ⟨z,q,g,10+1+w+1,?_,?_,?_,?_,by omega⟩
  · unfold popEnd
    refine (Routine.branch_runs test (Routine.seq_runs 27 pr br)).mono le_rfl ?_
    change max s.size (max s.size u.size) ≤ s.size
    omega
  · refine ⟨?_,heap,disj,?_,?_,?_,?_⟩ <;>
      simp +decide [z,shape,keep 24 (by decide),keep 25 (by decide),keep 27 (by decide),
        keep 28 (by decide),ok.first,ok.last,ok.nil,ok.unit]
  · simp +decide [z,keep 29 (by decide),ok.key]
  · simp +decide [z,keep 30 (by decide),ok.pay]

theorem popEmpty {d : Fin 32} {l : Fields} (a : Ready s [] p h f)
    (hd : s.reg d = .nil) :
    ∃ t q g w, (popEnd d l).Runs s t w s.size ∧ Ready t [] q g f ∧
      t.reg 29 = .nil ∧ t.reg 30 = .nil ∧ w + C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  let t := (s.put 29 .nil).put 30 .nil
  have test : (Comparison.equal 0 27).target s = some true := by
    simp [Comparison.target,(emptyShape a).1,a.null]
  have rd : ((readEnd d).toRoutine 27).Runs s t 4 s.size :=
    (Step.sound _ _ (by simp [readEnd,Step.exec,hd,a.null,t])).1
  unfold popEnd
  refine ⟨t,p,h,5,(Routine.branch_runs test rd).mono le_rfl (by simp),?_,?_,?_,by omega⟩
  · refine ⟨?_,a.heap,a.disj,?_,?_,?_,?_⟩ <;>
      simp +decide [t,Store.put,a.shape,a.left,a.right,a.null,a.unit]
  · simp +decide [t,Store.put]
  · simp [t,Store.put]


theorem Ready.distinct (a : Ready s xs p h f) (many : 1 < xs.length) : s.reg 24 ≠ s.reg 25 := by
  have ne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [a.left,a.right,firstPtr,lastPtr,List.head?_eq_some_head ne,List.getLast?_eq_getLast_of_ne_nil ne]
  simp only [Option.map_some,optPtr,ne_eq,Word.ptr.injEq]
  intro eq
  have inj := a.unique.getElem_inj_iff (i:=0) (j:=xs.length-1) (hi:=by simp;omega) (hj:=by simp;omega)
  rw [List.getElem_map,List.getElem_map,← List.head_eq_getElem ne,← List.getLast_eq_getElem ne] at inj
  have := inj.mp eq
  omega
