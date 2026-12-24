module

public import DCH.Parametric.QueryPageMachine
public import DCH.Machine.MakeRecord
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Physical construction of query pages during a record-key page edit.
The construction keeps references to the extremal historical keys. A
new fork computes its separator by arithmetic on their stored endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageEditMachine
open BTree BTree.Addressed.DirectoryMachine QueryPageMachine PointerMachine
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow Merger.Physical.BridgeCode
open scoped Classical

abbrev Mem := PointerMachine.Store 16 4
abbrev Code := Script 16 4
abbrev Words := Fin 4 → Word
def Kept (h k : Heap 4) := ∀ i r,h.lookup i=some r → k.lookup i=some r

def keyRow (a : Ratio) := row (.scalar a.num) (.scalar a.den) .nil .nil
def descRow (lo hi root : ℕ) := row (.ptr lo) (.ptr hi) (.ptr root) .nil

structure Ref {α : Type} (addr : α → ℕ) (heap : Heap 4) (p : RecordKeys.Page α) (i : ℕ) : Prop where
  read : ∃ lo hi root, heap.lookup i=some (descRow lo hi root) ∧
    heap.lookup lo=some (keyRow (endpoint p.low)) ∧ heap.lookup hi=some (keyRow (endpoint p.high)) ∧
    Stored (fun c => addr c.data) heap (directory p) root

theorem Ref.mono {α} {addr : α → ℕ} {h k p i} (v : Ref addr h p i) (keep : Kept h k) : Ref addr k p i := by
  obtain ⟨lo,hi,root,lk,low,high,tree⟩ := v.read
  exact ⟨lo,hi,root,keep _ _ lk,keep _ _ low,keep _ _ high,tree.mono keep⟩

abbrev make := PointerMachine.MakeRecord.make
abbrev made := PointerMachine.MakeRecord.made
export PointerMachine.MakeRecord (make_runs)

/-- The two temporaries hold coordinates of the left child's high
endpoint and the right child's low endpoint. -/
def midpointCode : Code := ops [
  .assignment (.arithmetic .mul 8 11 8),.assignment (.arithmetic .mul 10 9 10),
  .assignment (.arithmetic .add 8 10 8),.assignment (.constant 2 13),
  .assignment (.arithmetic .mul 13 9 9),.assignment (.arithmetic .mul 9 11 9),
  .assignment (.constant 0 12)]

def magnitude : Code := .branch (.less 8 12) (assign (.arithmetic .sub 12 8 13)) (assign (.copy 8 13))
def normalize : Code := .branch (.less 9 12)
  (ops [.assignment (.arithmetic .sub 12 8 8),.assignment (.arithmetic .sub 12 9 9)])
  (.branch (.equal 9 12) (ops [.assignment (.constant 0 8),.assignment (.constant 1 9)]) .skip)
def decodeCode : Code := .seq magnitude (.seq (assign (.arithmetic .sub 9 13 9)) normalize)

private theorem decode_exec (s : Mem) (a : Ratio)
    (num : s.reg 8=.scalar a.num) (den : s.reg 9=.scalar a.den) (zero : s.reg 12=.scalar 0) :
    ∃ u, decodeCode.exec s=some u ∧ u.heap=s.heap ∧
      u.reg 8=.scalar (decodedRatio a).num ∧ u.reg 9=.scalar (decodedRatio a).den ∧
      ∀ i : Fin 16,i≠8 → i≠9 → i≠13 → u.reg i=s.reg i := by
  let m := s.put 13 (.scalar |a.num|)
  let delta := a.den-|a.num|
  let v := m.put 9 (.scalar delta)
  have first : magnitude.exec s = some m := by
    by_cases h : a.num<0
    · simp [magnitude,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,Arithmetic.eval,num,zero,h,m,abs_of_neg h]
    · simp [magnitude,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,num,zero,h,m,abs_of_nonneg (le_of_not_gt h)]
  have sub : (assign (.arithmetic .sub 9 13 9) : Code).exec m=some v := by
    simp [m,v,delta,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,den]
  have u8 : v.reg 8=.scalar a.num := num
  have u9 : v.reg 9=.scalar delta := rfl
  have u12 : v.reg 12=.scalar 0 := zero
  by_cases pos : 0<delta
  · refine ⟨v,?_,rfl,?_,?_,?_⟩
    · simp [decodeCode,first,sub,normalize,Script.exec,Comparison.target,u9,u12,not_lt.mpr pos.le,pos.ne']
    · simpa [decodedRatio,show 0<a.den-|a.num| from pos] using u8
    · simpa [decodedRatio,show 0<a.den-|a.num| from pos] using u9
    · intro j _ h h';simp [v,m,Store.put,Function.update_of_ne,h,h']
  · by_cases neg : delta<0
    · let w := (v.put 8 (.scalar (-a.num))).put 9 (.scalar (-delta))
      refine ⟨w,?_,rfl,?_,?_,?_⟩
      · simp only [decodeCode,Script.exec,first,Option.bind_some,sub]
        simp [normalize,Script.exec,Comparison.target,u9,u12,neg,ops,Atom.exec,Assignment.eval,Arithmetic.eval,
          u8,Store.put,Function.update,w]
      · simp [w,Store.put,Function.update,decodedRatio,←show delta=a.den-|a.num| from rfl,pos,neg]
      · simp [w,Store.put,decodedRatio,←show delta=a.den-|a.num| from rfl,pos,neg]
      · intro j h₁ h₂ h₃;simp [w,v,m,Store.put,Function.update_of_ne,h₁,h₂,h₃]
    · have eq : delta=0 := le_antisymm (le_of_not_gt pos) (le_of_not_gt neg)
      let w := (v.put 8 (.scalar 0)).put 9 (.scalar 1)
      refine ⟨w,?_,rfl,?_,?_,?_⟩
      · simp [decodeCode,first,sub,normalize,Script.exec,Comparison.target,u9,u12,eq,ops,Atom.exec,
          Assignment.eval,w]
      · simp [w,Store.put,Function.update,decodedRatio,←show delta=a.den-|a.num| from rfl,pos,neg,Ratio.scalar]
      · simp [w,Store.put,decodedRatio,←show delta=a.den-|a.num| from rfl,pos,neg,Ratio.scalar]
      · intro j h₁ h₂ h₃;simp [w,v,m,Store.put,Function.update_of_ne,h₁,h₂,h₃]

def prepare : Code := ops [.read 0 0 2,.read 1 1 3,.read 0 2 4,.read 1 2 5,
  .read 0 1 6,.read 1 0 7,.read 6 0 8,.read 6 1 9,.read 7 0 10,.read 7 1 11,.assignment (.clear 15)]
def compute := Script.seq prepare (.seq midpointCode decodeCode)
def forkFields : Fin 4 → Fin 16 := ![8,9,4,5]
def descFields : Fin 4 → Fin 16 := ![2,3,14,15]
def link : Routine 16 4 := .seq 0 (compute.code 0) (.seq 0 (make 14 forkFields) (make 0 descFields))


private theorem midpoint_exec (s : Mem) (a b : Ratio)
    (an : s.reg 8=.scalar a.num) (ad : s.reg 9=.scalar a.den)
    (bn : s.reg 10=.scalar b.num) (bd : s.reg 11=.scalar b.den) :
    ∃ u, midpointCode.exec s=some u ∧ u.heap=s.heap ∧
      u.reg 8=.scalar (midpoint a b).num ∧ u.reg 9=.scalar (midpoint a b).den ∧ u.reg 12=.scalar 0 ∧
      ∀ i : Fin 16,i.val<8 ∨ i=15 → u.reg i=s.reg i := by
  let d := (midpoint a b).den
  let n := (midpoint a b).num
  let u := ((((((s.put 8 (.scalar (a.num*b.den))).put 10 (.scalar (b.num*a.den))).put 8 (.scalar n)).put
      13 (.scalar 2)).put 9 (.scalar (2*a.den))).put 9 (.scalar d)).put 12 (.scalar 0)
  refine ⟨u,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp [midpointCode,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      Function.update,an,ad,bn,bd,u,n,d,QueryPageMachine.midpoint]
  · intro i hi
    have h8 : i≠8 := by omega
    have h9 : i≠9 := by omega
    have h10 : i≠10 := by omega
    have h12 : i≠12 := by omega
    have h13 : i≠13 := by omega
    simp [u,Store.put,Function.update_of_ne,h8,h9,h10,h12,h13]

/-- The route row and the descriptor are the two fresh records of a
single page constructor. Removing both recovers its exact input heap. -/
structure Pair (h k : Heap 4) (i : ℕ) : Prop where
  rows : ∃ r route desc,r∉h.keys ∧ i∉h.keys ∧ i≠r ∧ desc 2=.ptr r ∧
    k=(h.insert r route).insert i desc

private theorem fresh_absent (h : Heap 4) : fresh h∉h.keys :=
  fun hit => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hit)

private theorem pair_of_makes (h : Heap 4) (routing desc : Words)
    (bound : desc 2=.ptr (fresh h)) :
    let h₁ := h.insert (fresh h) routing
    Pair h (h₁.insert (fresh h₁) desc) (fresh h₁) := by
  let h₁ := h.insert (fresh h) routing
  have new_ := fresh_absent h₁
  refine ⟨fresh h,routing,desc,fresh_absent h,?_,?_,bound,rfl⟩
  · intro hit;exact new_ (by simp [h₁,Finmap.mem_keys,Finmap.mem_keys.mp hit])
  · intro eq;exact new_ (by rw [eq];simp [h₁,Finmap.mem_keys])

/-- One actual fork edit. The two source pages share their routing trees
and extremal key rows with the result. The code allocates exactly two
records irrespective of page height. -/
theorem link_owned_runs {α : Type} (addr : α → ℕ) (s : Mem) (l r : RecordKeys.Page α) {a b : ℕ}
    (left : Ref addr s.heap l a) (right : Ref addr s.heap r b)
    (lp : s.reg 0=.ptr a) (rp : s.reg 1=.ptr b) :
    ∃ u i, link.Runs s u 90 (s.size+2) ∧ u.reg 0=.ptr i ∧ Ref addr u.heap (RecordKeys.Page.link l r) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 ∧ Pair s.heap u.heap i := by
  obtain ⟨lo,inner,lv,lhead,llo,lhi,ls⟩ := left.read
  obtain ⟨other,hi,rv,rhead,rlo,rhi,rs⟩ := right.read
  let A := endpoint l.high
  let B := endpoint r.low
  let m := ((((((((((s.put 2 (.ptr lo)).put 3 (.ptr hi)).put 4 (.ptr lv)).put 5 (.ptr rv)).put
    6 (.ptr inner)).put 7 (.ptr other)).put 8 (.scalar A.num)).put 9 (.scalar A.den)).put
    10 (.scalar B.num)).put 11 (.scalar B.den)).put 15 .nil
  have pre : prepare.exec s=some m := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,m,Store.put,Function.update,lp,rp,lhead,rhead,
      lhi,rlo,descRow,keyRow,row,A,B]
  obtain ⟨w,mid,wh,num,den,zero,pass⟩ := midpoint_exec m A B rfl rfl rfl rfl
  obtain ⟨v,dec,vh,n,d,parts⟩ := decode_exec w (midpoint A B) num den zero
  have run : compute.exec s=some v := by simp [compute,Script.exec,pre,mid,dec]
  let use := separator l.high r.low
  have preserved (j : Fin 16) (hj : j.val<8 ∨ j=15) : v.reg j=m.reg j := by
    rw [parts j (by omega) (by omega) (by omega),pass j hj]
  let fork := made v 14 forkFields
  let u := made fork 0 descFields
  let ft := fresh v.heap
  let it := fresh fork.heap
  let out := row (.scalar use.num) (.scalar use.den) (.ptr lv) (.ptr rv)
  have fw : v.reg ∘ forkFields=out := by
    funext j
    fin_cases j
    · exact n
    · exact d
    · exact preserved 4 (by decide)
    · exact preserved 5 (by decide)
  have dw : fork.reg ∘ descFields=descRow lo hi ft := by
    funext j
    fin_cases j
    · exact preserved 2 (by decide)
    · exact preserved 3 (by decide)
    · rfl
    · exact preserved 15 (by decide)
  have base : v.heap=s.heap := vh.trans wh
  have fk : Kept v.heap fork.heap := (insert_fresh ..).1
  have fsz : fork.size=v.size+1 := (insert_fresh ..).2
  have uk : Kept fork.heap u.heap := (insert_fresh ..).1
  have usz : u.size=fork.size+1 := (insert_fresh ..).2
  have vk : Kept v.heap u.heap := fun i v lk => uk i v (fk i v lk)
  have keep : Kept s.heap u.heap := base ▸ vk
  have size : v.size=s.size := congrArg (fun h => h.keys.card) base
  have frow : fork.heap.lookup ft=some out := by
    change (v.heap.insert ft (v.reg ∘ forkFields)).lookup ft=some out
    rw [fw]; exact Finmap.lookup_insert _
  have desc : u.heap.lookup it=some (descRow lo hi ft) := by
    change (fork.heap.insert it (fork.reg ∘ descFields)).lookup it=_
    rw [dw];exact Finmap.lookup_insert _
  obtain ⟨ev,_⟩ := compute.sound 0 run
  have go := Routine.seq_runs 0 ev (Routine.seq_runs 0 (make_runs v 14 forkFields (by decide))
    (make_runs fork 0 descFields (by decide)))
  exact ⟨u,it,go.mono (by decide) (by simp only [fsz,size];omega),rfl,
    ⟨lo,hi,ft,desc,keep _ _ llo,keep _ _ rhi,
      .fork use (QueryPageMachine.separator_value l.high r.low) (uk _ _ frow) (ls.mono keep) (rs.mono keep)⟩,keep,by omega,base ▸ pair_of_makes v.heap _ _ (show (fork.reg ∘ descFields) 2=_ from rfl)⟩


theorem link_runs {α : Type} (addr : α → ℕ) (s : Mem) (l r : RecordKeys.Page α) {a b : ℕ}
    (left : Ref addr s.heap l a) (right : Ref addr s.heap r b)
    (lp : s.reg 0=.ptr a) (rp : s.reg 1=.ptr b) :
    ∃ u i, link.Runs s u 90 (s.size+2) ∧ u.reg 0=.ptr i ∧ Ref addr u.heap (RecordKeys.Page.link l r) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 := by
  obtain ⟨u,i,tr,ptr,page,keep,sz,_⟩ := link_owned_runs addr s l r left right lp rp
  exact ⟨u,i,tr,ptr,page,keep,sz⟩

abbrev EditMem := PointerMachine.Store (16+4) 4
abbrev EditCode := Script (16+4) 4

def sibling {α} : RecordKeys.Page.Frame α → RecordKeys.Page α
  | .left s | .right s => s

def side {α} : RecordKeys.Page.Frame α → Word
  | .left _ => .nil
  | .right _ => .scalar 1

/-- Frames are the physical record of the search that found the edit.
Each frame contains the untouched sibling and the remaining path. -/
inductive Frames {α : Type} (addr : α → ℕ) (h : Heap 4) : Word → List (RecordKeys.Page.Frame α) → Prop
  | nil : Frames addr h .nil []
  | cons {p f tail s frames} (lk : h.lookup p=some (row (side f) (.ptr s) tail .nil))
      (sib : Ref addr h (sibling f) s) (rest : Frames addr h tail frames) :
      Frames addr h (.ptr p) (f::frames)

theorem Frames.mono {α} {addr : α → ℕ} {h k w xs} (v : Frames addr h w xs) (keep : Kept h k) :
    Frames addr k w xs := by
  induction v with
  | nil => exact .nil
  | cons lk sib _ ih => exact .cons (keep _ _ lk) (sib.mono keep) ih

def pull : EditCode := .seq (ops [.read 16 0 18,.read 16 1 1,.read 16 2 16])
  (.branch (.equal 18 17) .skip
    (ops [.assignment (.copy 0 19),.assignment (.copy 1 0),.assignment (.copy 19 1)]))

def flag : EditCode := .branch (.equal 16 17) (set 18 1) (assign (.clear 18))
def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def body : Routine (16+4) 4 := .seq 0 (pull.code 0) (.seq 0 (link.bank 4) (flag.code 0))
def loop : Routine (16+4) 4 := .repeatWhile (.equal 18 17) 0 body
def close : Routine (16+4) 4 := .seq 0 ((Script.seq (assign (.clear 17)) flag).code 0) loop

theorem flag_exec (s : EditMem) (nil_ : s.reg 17=.nil) :
    flag.exec s=some (s.put 18 (flagWord (s.reg 16))) := by
  by_cases fail : s.reg 16=.nil <;> simp [flag,flagWord,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval,nil_,fail]

theorem pull_run {α : Type} (addr : α → ℕ) (s : EditMem) (child : RecordKeys.Page α)
    {f a ptr sib tail} (lk : s.heap.lookup ptr=some (row (side f) (.ptr sib) tail .nil))
    (rep : Ref addr s.heap child a) (stored : Ref addr s.heap (sibling f) sib)
    (root : s.reg 0=.ptr a) (cursor : s.reg 16=.ptr ptr) (nil_ : s.reg 17=.nil) :
    ∃ (v : EditMem) (l r : RecordKeys.Page α) (i j : ℕ), (pull.code 0).Runs s v 15 s.size ∧ v.heap=s.heap ∧
      v.reg 0=.ptr i ∧ v.reg 1=.ptr j ∧ v.reg 16=tail ∧ v.reg 17=.nil ∧
      Ref addr v.heap l i ∧ Ref addr v.heap r j ∧ f.enclose child=RecordKeys.Page.link l r := by
  let m := ((s.put 18 (side f)).put 1 (.ptr sib)).put 16 tail
  have load_ : (ops [.read 16 0 18,.read 16 1 1,.read 16 2 16] : EditCode).exec s=some m := by
    simp [ops,Script.exec,Atom.exec,Store.put,Function.update,cursor,lk,row,m]
  cases f with
  | left r =>
    have ev : pull.exec s=some m := by
      simp [pull,Script.exec,load_,Comparison.target,show m.reg 18=.nil from rfl,show m.reg 17=.nil from nil_]
    exact ⟨m,child,r,a,sib,(pull.sound 0 ev).1.mono (by decide) le_rfl,rfl,root,rfl,rfl,nil_,rep,stored,rfl⟩
  | right l =>
    let w := ((m.put 19 (.ptr a)).put 0 (.ptr sib)).put 1 (.ptr a)
    have ev : pull.exec s=some w := by
      simp only [pull,Script.exec,load_,Option.bind_some]
      simp [Script.exec,Comparison.target,ops,Atom.exec,Assignment.eval,w,Store.put,Function.update,m,root,side,nil_]
    exact ⟨w,l,child,sib,a,(pull.sound 0 ev).1.mono (by decide) le_rfl,rfl,rfl,rfl,rfl,nil_,stored,rep,rfl⟩

private theorem loop_runs {α : Type} (addr : α → ℕ) (s : EditMem) (p : RecordKeys.Page α) {i w fs}
    (rep : Ref addr s.heap p i) (frames : Frames addr s.heap w fs) (start : s.reg 0=.ptr i)
    (cursor : s.reg 16=w) (nil_ : s.reg 17=.nil) (ready : s.reg 18=flagWord w) :
    ∃ u n, loop.Runs s u (120*fs.length+1) (s.size+2*fs.length) ∧ u.reg 0=.ptr n ∧
      Ref addr u.heap (RecordKeys.Page.close fs p).ret n ∧ Kept s.heap u.heap ∧ u.size=s.size+2*fs.length := by
  induction fs generalizing s p i w with
  | nil =>
    cases frames
    have no : (Comparison.equal 18 17).target s=some false := by simp [Comparison.target,nil_,ready,flagWord]
    exact ⟨s,i,(Routine.while_done (reg:=0) (body:=body) no).mono (by simp) (by simp),start,rep,
      fun _ _ lk => lk,by simp⟩
  | cons f fs ih =>
    cases frames with | @cons hd _ tail sib _ lk ok rest =>
      obtain ⟨v,l,r,i,j,pull_,same,lp,rp,next,vnil,left,right,eq⟩ := pull_run addr s p lk rep ok start cursor nil_
      obtain ⟨m,n,merged,ptr,built,kept,size⟩ := link_runs addr v.base l r left right lp rp
      let b := m.extend v.extra
      have mergeRun := link.bank_runs v.extra merged
      rw [Store.extend_base] at mergeRun
      have b0 : b.reg 0=.ptr n := ptr
      have b16 : b.reg 16=tail := next
      have b17 : b.reg 17=.nil := vnil
      let z := b.put 18 (flagWord tail)
      have out : flag.exec b=some z := by simpa only [b16] using flag_exec b b17
      have ks : Kept s.heap z.heap := same ▸ kept
      have sz : v.size=s.size := congrArg (fun h => h.keys.card) same
      have szb : b.size=s.size+2 := size.trans (congrArg (fun a => a+2) sz)
      have szz : z.size=s.size+2 := szb
      obtain ⟨u,e,run,ans,tree,ku,us⟩ := ih z (f.enclose p) (eq ▸ built) (rest.mono ks) b0 b16 b17 rfl
      have go : (Comparison.equal 18 17).target s=some true := by simp [Comparison.target,nil_,ready,flagWord]
      have walk := Routine.while_step go (Routine.seq_runs 0 pull_ (Routine.seq_runs 0 mergeRun (flag.sound 0 out).1)) run
      refine ⟨u,e,walk.mono ?_ ?_,ans,tree,fun i r lk => ku i r (ks i r lk),?_⟩
      · change 15+1+(90+1+2)+2+(120*fs.length+1)≤120*(fs.length+1)+1
        omega
      · change max (max s.size (max s.size (max (v.size+2) b.size))) (max z.size (z.size+2*fs.length)) ≤ _
        rw [sz,szb,szz,List.length_cons];omega
      · simp only [List.length_cons];omega

/-- Rebuild a non-overflow replacement path. The new page is exactly the
one used by the single-child branch of `RecordKeys.Store.repair`. -/
theorem close_runs {α : Type} (addr : α → ℕ) (s : EditMem) (p : RecordKeys.Page α) {i w fs}
    (rep : Ref addr s.heap p i) (frames : Frames addr s.heap w fs)
    (start : s.reg 0=.ptr i) (cursor : s.reg 16=w) :
    ∃ u n, close.Runs s u (120*fs.length+6) (s.size+2*fs.length) ∧ u.reg 0=.ptr n ∧
      Ref addr u.heap (RecordKeys.Page.close fs p).ret n ∧ Kept s.heap u.heap ∧ u.size=s.size+2*fs.length := by
  let b := s.put 17 .nil
  let z := b.put 18 (flagWord w)
  have ev : (Script.seq (assign (.clear 17)) flag).exec s=some z := by
    have mark := flag_exec b rfl
    change flag.exec b=some (b.put 18 (flagWord (s.reg 16))) at mark
    rw [cursor] at mark
    simpa [Script.exec,assign,Atom.exec,Assignment.eval,b,z] using mark
  obtain ⟨u,n,walk,ptr,page,keep,size⟩ := loop_runs addr z p rep frames start cursor rfl rfl
  have trace := Routine.seq_runs 0 ((Script.seq (assign (.clear 17)) flag).sound 0 ev).1 walk
  exact ⟨u,n,trace.mono (by change 4+1+(120*fs.length+1)≤_;omega) (by change max s.size (s.size+2*fs.length)≤_;omega),
    ptr,page,keep,size⟩


def tipFields : Fin 4 → Fin 16 := ![15,15,4,15]
def tip : Routine 16 4 := .seq 0 ((assign (.clear 15) : Code).code 0) (.seq 0 (make 14 tipFields) (make 0 descFields))

theorem tip_owned_runs {α : Type} (addr : α → ℕ) (s : Mem) (e : RecordKeys.Item α) {lo hi : ℕ}
    (lk : s.heap.lookup lo=some (keyRow (endpoint e.lo))) (rk : s.heap.lookup hi=some (keyRow (endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data)) :
    ∃ u i, tip.Runs s u 23 (s.size+2) ∧ u.reg 0=.ptr i ∧ Ref addr u.heap (.tip e) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 ∧ Pair s.heap u.heap i := by
  let v := s.put 15 .nil
  let k := made v 14 tipFields
  let u := made k 0 descFields
  let d := fresh v.heap
  let i := fresh k.heap
  have clear_ : (assign (.clear 15) : Code).exec s=some v := rfl
  have fk : Kept s.heap k.heap := (insert_fresh ..).1
  have uk : Kept k.heap u.heap := (insert_fresh ..).1
  have keep : Kept s.heap u.heap := fun i r lk => uk i r (fk i r lk)
  have sz : k.size=s.size+1 := (insert_fresh ..).2
  have sz' : u.size=k.size+1 := (insert_fresh ..).2
  have val : v.reg ∘ tipFields=row .nil .nil (.ptr (addr e.data)) .nil := by
    funext j;fin_cases j <;> first | rfl | exact child
  have desc : k.reg ∘ descFields=descRow lo hi d := by
    funext j;fin_cases j <;> first | rfl | exact low | exact high
  have cell : k.heap.lookup d=some (row .nil .nil (.ptr (addr e.data)) .nil) := by
    change (v.heap.insert d (v.reg ∘ tipFields)).lookup d=_
    rw [val];exact Finmap.lookup_insert _
  have out : u.heap.lookup i=some (descRow lo hi d) := by
    change (k.heap.insert i (k.reg ∘ descFields)).lookup i=_
    rw [desc];exact Finmap.lookup_insert _
  have run := Routine.seq_runs 0 ((assign (.clear 15) : Code).sound 0 clear_).1
    (Routine.seq_runs 0 (make_runs v 14 tipFields (by decide)) (make_runs k 0 descFields (by decide)))
  exact ⟨u,i,run.mono (by decide) (by change max s.size (max (s.size+1) (k.size+1))≤_;rw [sz];omega),rfl,
    ⟨lo,hi,d,out,keep _ _ lk,keep _ _ rk,.tip (uk _ _ cell)⟩,keep,by omega,pair_of_makes s.heap _ _ (show (k.reg ∘ descFields) 2=_ from rfl)⟩

theorem tip_runs {α : Type} (addr : α → ℕ) (s : Mem) (e : RecordKeys.Item α) {lo hi : ℕ}
    (lk : s.heap.lookup lo=some (keyRow (endpoint e.lo))) (rk : s.heap.lookup hi=some (keyRow (endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data)) :
    ∃ u i, tip.Runs s u 23 (s.size+2) ∧ u.reg 0=.ptr i ∧ Ref addr u.heap (.tip e) i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2 := by
  obtain ⟨u,i,tr,ptr,page,keep,sz,_⟩ := tip_owned_runs addr s e lk rk low high child
  exact ⟨u,i,tr,ptr,page,keep,sz⟩

def replace : Routine (16+4) 4 := .seq 0 (tip.bank 4) close

/-- The one-child branch of the addressed page-repair algorithm. The
input is the updated child's descriptor fields and the original focus. -/
theorem replace_runs {α : Type} (addr : α → ℕ) (s : EditMem) (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α) {lo hi w}
    (lk : s.heap.lookup lo=some (keyRow (endpoint e.lo))) (rk : s.heap.lookup hi=some (keyRow (endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr s.heap w focus.path) (cursor : s.reg 16=w) :
    ∃ u i p, replace.Runs s u (120*focus.path.length+30) (s.size+2*(focus.path.length+1)) ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr i ∧ Ref addr u.heap p i ∧
      Kept s.heap u.heap ∧ u.size=s.size+2*(focus.path.length+1) := by
  obtain ⟨m,n,made_,atTip,freshPage,keep,sz⟩ := tip_runs addr s.base e lk rk low high child
  let v := m.extend s.extra
  have prep := tip.bank_runs s.extra made_
  rw [Store.extend_base] at prep
  have vz : v.size=s.size+2 := sz
  obtain ⟨u,i,closed,head,out,keep',sz'⟩ := close_runs addr v (.tip e) freshPage (frames.mono keep) atTip cursor
  have run := Routine.seq_runs 0 prep closed
  exact ⟨u,i,_,run.mono (by omega) (by change max (s.size+2) (v.size+_)≤_;omega),rfl,head,out,
    fun a r lk => keep' a r (keep a r lk),by omega⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageEditMachine
