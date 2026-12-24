module

public import DCH.Merger.Machine.PartnerProbe
public import DCH.Merger.Machine.HandleStream
import Mathlib.Tactic

/-! Write an opposite occurrence into a private field of a new shell.
Only that field changes; both input chains remain valid for the next
iteration. The chosen address is characterized by coordinate equality. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Partners
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def partner (p : Point) (ys : List Cell) := ys.find? (fun v => decide (v.point=p))

theorem find_rest {p q : Point} (le_ : p.1≤q.1) (ys : List Cell) :
    partner q (rest p ys)=partner q ys := by
  induction ys with
  | nil => rfl
  | cons v vs ih =>
    by_cases lt : v.point.1<p.1
    · have ne : v.point≠q := fun e => (lt_of_lt_of_le lt le_).ne (congrArg Prod.fst e)
      simpa [rest,partner,List.find?,lt,ne] using ih
    · simp [rest,lt]

theorem hit_eq {p : Point} {ys : List Cell} (ord : Alignment.Increasing ys) :
    hit p (rest p ys)=partner p ys := by
  induction ys with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨all_,ord⟩ := List.pairwise_cons.mp ord
    by_cases lt : v.point.1<p.1
    · have ne : v.point≠p := fun e => lt.ne (congrArg Prod.fst e)
      simpa [rest,partner,List.find?,lt,ne] using ih ord
    · by_cases eq : v.point=p
      · simp [hit,partner,rest,List.find?,eq]
      · have none_ : partner p vs=none := by
          apply List.find?_eq_none.mpr
          intro q h
          have ne : q.point≠p := fun z => ((le_of_not_gt lt).trans_lt (all_ q h)).ne (congrArg Prod.fst z).symm
          simp [ne]
        simpa [hit,partner,rest,List.find?,Option.filter,lt,eq] using none_.symm

theorem chain_rest (h : Storage) (p : Point) (ys : List Cell) (cy : Chain h 1 ys) : Chain h 1 (rest p ys) := by
  induction ys with
  | nil => trivial
  | cons v vs ih =>
    by_cases lt : v.point.1<p.1
    · simpa [rest,lt] using ih cy.tail
    · simpa [rest,lt] using cy

theorem chain_set {h : Storage} (a : ℕ) (w : Word) (xs : List Cell) (src : Chain h 1 xs) :
    Chain (setField h a 5 w) 1 xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨r,lk,base,next,br,tail⟩ := src
    have fields (f : Fin 9) (nf : f≠5) : FingerTree.Code.read (setField h a 5 w) x.addr f=some (r f) := by
      rw [read_set_other _ _ _ _ _ _ (.inr nf)];simp [FingerTree.Code.read,lk]
    obtain ⟨r',lk',b'⟩ := fetch (fields 0 (by decide))
    exact ⟨r',lk',b'.trans base,by simpa [FingerTree.Code.read,lk',next] using fields 1 (by decide),
      base_copy br (fun f hf => read_set_other _ _ _ _ _ _ (.inr (by rcases hf with rfl|rfl <;> decide))),ih tail⟩

def written (m : Memory) (x : Cell) (xs : List Cell) (v : Option Cell) : Memory :=
  {(m.set 0 (head xs)) with heap:=setField m.heap x.addr 5 (ptr (v.map Cell.addr))}

theorem mark (m : Memory) (x : Cell) (xs ys : List Cell) (cmp : Comparing m x ys) (cx : Chain m.heap 1 (x::xs)) :
    let choice := hit x.point ys
    let z := written m x xs choice
    Walk (site choice) 0 m z 4 ∧ Finger z xs ys ∧ z.regs 9=m.regs 9 := by
  let v := hit x.point ys
  let h := setField m.heap x.addr 5 (ptr (v.map Cell.addr))
  let t : Memory := {m with heap:=h}
  obtain ⟨r,lk,_,next,_,_⟩ := cx
  have live : x.addr∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have pointer (choice : Cell) (hv : v=some choice) : m.regs 1=.ptr choice.addr := by
    rw [cmp.other]
    cases ys with
    | nil => simp [v,hit] at hv
    | cons y ys =>
      obtain ⟨rfl,_⟩ : y=choice ∧ choice.point=x.point := by simpa [v,hit] using hv
      rfl
  have put : runOps m (blocks (site v)).ops=some t := by
    cases hv : v with
    | none =>
      have wr := doWrite (src:=2) (field:=5) m cmp.current live
      rw [cmp.zero] at wr
      simp [site,blocks,runOps,wr,t,h,hv,ptr]
    | some y =>
      have wr := doWrite (src:=1) (field:=5) m cmp.current live
      rw [pointer y hv] at wr
      simp [site,blocks,runOps,wr,t,h,hv,ptr]
  have step_ := block blocks (b:=site v) (dst:=9) (m:=m) (n:=t) put (by cases v <;> rfl)
  have rd : FingerTree.Code.read t.heap x.addr 1=some (head xs) := by
    change FingerTree.Code.read (setField m.heap x.addr 5 _) x.addr 1=_
    rw [read_set_other _ _ _ _ _ _ (.inr (by decide))]; simp [FingerTree.Code.read,lk,next]
  have adv := doRead (dst:=0) t cmp.current rd
  have final_ := block blocks (b:=9) (dst:=0) (m:=t) (n:=written m x xs v)
    (by simp [blocks,runOps,adv,written,t,h,Memory.set]) rfl
  refine ⟨?_,by constructor <;> simp [written,Memory.set,Function.update,cmp.other,cmp.zero],
    by simp [written,Memory.set,Function.update]⟩
  have cost : (blocks (site v)).ops.length=1 ∧ ((blocks (site v)).ops.map Op.allocations).sum=0 := by cases v <;> exact ⟨rfl,rfl⟩
  have first : Walk (site v) 9 m t 2 := by simpa only [cost.1,cost.2,Nat.add_zero] using step_
  have last : Walk 9 0 t (written m x xs v) 2 := by simpa [blocks,Op.allocations] using final_
  simpa [t,h,set_keys] using first.then_ last

end DCH.Merger.Physical.SharedHandle.Partners
