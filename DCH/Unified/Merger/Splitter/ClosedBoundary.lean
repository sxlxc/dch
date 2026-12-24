module
public import DCH.Unified.Merger.Splitter.ClosedTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

def Stored (h : Rows) (x : Item) :=
  ∃ r, h.lookup x.addr = some r ∧ r lowField = .scalar x.key ∧ r payloadField = x.payload

variable {s right : Mem} {orig xs ys zs : List Item} {h g b f : Rows} {p q : ℕ}
  {c : ProtectedColoring orig.length} {oracle : Program} {cost : ℕ}

theorem Stored.lift {x : Item} (st : Stored h x) (ex : Scan.Extends h g) : Stored g x := by
  obtain ⟨r,l,k,v⟩ := st
  exact ⟨r,ex _ _ l,k,v⟩

theorem packetItems (pkt : Packet f ys g) :
    Scan.Extends f g ∧ ∀ x ∈ ys, Stored g x := by
  induction pkt with
  | nil => exact ⟨fun _ _ e => e,by simp⟩
  | @cons i _ _ r _ fresh key pay _ _ ih =>
    have ex := Scan.Extends.alloc (r:=r) fresh
    refine ⟨ih.1.trans ex,fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl|tail
    · exact ⟨r,Finmap.lookup_insert _,key,pay⟩
    exact (ih.2 x tail).lift ex

/-- The right tree remains framed throughout a fresh-packet stage. -/
structure StageRep (s right : Mem) (xs ys zs : List Item) (p q : ℕ) (h g b f : Rows) : Prop where
  left : OpenTreeRep s xs p h g
  rightTree : OpenTreeRep right zs q b f
  packet : Packet (b ∪ f) ys g
  cursor : s.reg 31 = firstPtr ys
  last : s.reg 30 = firstPtr zs

theorem StageRep.access (a : StageRep s right xs ys zs p q h g b f) :
    Scan.Extends f s.heap ∧ ∀ x ∈ xs ++ ys ++ zs, Stored s.heap x := by
  have eg : Scan.Extends g s.heap := by rw [a.left.heap];exact frameExt a.left.disj
  obtain ⟨ex,all⟩ := packetItems a.packet
  refine ⟨(frameExt a.rightTree.disj).trans (ex.trans eg),fun x m => ?_⟩
  simp only [List.mem_append] at m
  rcases m with (m|m)|m
  · exact a.left.lookup m
  · exact (all x m).lift eg
  · have st : Stored right.heap x := a.rightTree.lookup m
    rw [a.rightTree.heap] at st
    exact st.lift (ex.trans eg)

theorem StageRep.fingers (a : StageRep s right xs ys zs p q h g b f) :
    s.reg 25 = ptr (xs ++ ys ++ zs) xs.length ∧
    other s = ptr (xs ++ ys ++ zs) (xs.length+1) := by
  rw [a.left.right,←ptr_last,List.append_assoc,ptr_succ,List.getElem?_append_right le_rfl,
    Nat.sub_self]
  constructor
  · by_cases z : xs.length = 0
    · rw [z];rfl
    simp only [ptr,List.getElem?_append_left (by omega : xs.length-1 < xs.length)]
  · rw [other,a.cursor,a.last]
    cases ys with
    | nil => cases zs <;> rfl
    | cons => rfl

theorem Oracle.access (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values xs = values orig) (frame : Scan.Extends f s.heap)
    (items : ∀ x ∈ xs, Stored s.heap x) {i : ℕ} (hi : i ≤ orig.length) :
    Inspect oracle cost s.heap (s.reg 4) (s.reg 5) false (ptr xs i) (c.inspect i) ∧
    Inspect oracle cost s.heap (s.reg 4) (s.reg 5) true (ptr xs (i+1)) (c.inspect (i+1)) := by
  have len : xs.length = orig.length := by simpa [values] using congrArg List.length eq
  have real (j : ℕ) (lo : 0 < j) (up : j ≤ orig.length) (side : Bool) :
      Inspect oracle cost s.heap (s.reg 4) (s.reg 5) side (ptr xs j) (c.inspect j) := by
    have idx : j-1 < xs.length := by omega
    have val := congrArg (fun (l : List (ℝ × Word)) => l[j-1]?) eq
    simp only [values,List.getElem?_map,List.getElem?_eq_getElem idx,
      List.getElem?_eq_getElem (by omega : j-1 < orig.length),Option.map_some,Option.some.injEq,
      Prod.mk.injEq] at val
    obtain ⟨r,lk,_,pay⟩ := items _ (List.getElem_mem idx)
    rw [ptr_item lo (by omega)]
    exact .inr ⟨by simp,color.read frame lo up ⟨r,lk,pay.trans val.2⟩⟩
  constructor
  · by_cases z : i = 0
    · subst i;exact .inl ⟨rfl,by simp [ProtectedColoring.inspect,sentinel]⟩
    exact real _ (by omega) hi _
  · by_cases e : i = orig.length
    · subst i
      have := c.redEnd.isLt
      have := c.beforeBlue.isLt
      exact .inl ⟨by rw [←len,ptr_past],by simp [ProtectedColoring.inspect,sentinel];omega⟩
    exact real _ (by omega) (by omega) _

def boundaryOp := ops [.micro (.ifEq 31 27 (.copy 30 17) (.copy 31 17)),
  .micro (.copy 25 16),.micro (.copy 26 18),.ar .add 18 28 19]
def boundaryCode (oracle : Program) := seq (liftCode boundaryOp.code) (pairCode oracle)

theorem boundary_runs (a : StageRep s right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig) :
    ∃ t, Run (boundaryCode oracle) s t (2*cost+36) s.size ∧ Preserved s t ∧
      Seen t (ptr (xs ++ ys ++ zs)) xs.length (probe c.inspect xs.length) := by
  let u := (((s.put 17 (other s)).put 16 (s.reg 25)).put 18 (num xs.length)).put 19 (num (xs.length+1))
  have load_ : boundaryOp.code.Runs s u 8 s.size := by
    apply Op.sound
    simp +decide [boundaryOp,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,Store.put,
      a.left.null,num,other,u]
    split <;> simp +decide [a.left.count,a.left.unit]
  have ku : Preserved s u := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [u,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have co : Oracle oracle cost f (u.reg 4) (u.reg 5) orig c := by
    rw [ku.reg 4 (by decide),ku.reg 5 (by decide)];exact color
  have len : (xs ++ ys ++ zs).length = orig.length := by simpa [values] using congrArg List.length eq
  have rd := co.access eq a.access.1 a.access.2 (by simp at len;omega : xs.length ≤ orig.length)
  obtain ⟨t,go,k,out⟩ := pair_runs (ku.rep a.left).null
    (by simp +decide [u,Store.put,a.fingers.1]) (by simp +decide [u,Store.put,a.fingers.2])
    (by simp +decide [u,Store.put]) (by simp [u,Store.put]) rd.1 rd.2
  exact ⟨t,((lifted load_).seq go).mono (by omega) (by change max s.size s.size ≤ _;omega),
    ku.trans k,out⟩

end DCH.Unified.Merger.Splitter.ClosedTree
