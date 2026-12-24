module

public import DCH.Merger.Machine.BridgeBypass
public import DCH.Merger.EventSearch

/-! Realize a search window without storing numeric indices on the machine.
Both inclusive bounds are source pointers. An overshooting bypass is
rejected by comparing the target abscissa with the surviving bound. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

structure Tape {S : Finset Point} (A : SearchChain S) (side : Bool) where
  raw : ℕ → Position
  fence : Word
  model : ∀ i < A.length,(clipped (raw i) side fence).model=A.node i
  prev : ∀ i < A.length,0 < i → (clipped (raw i) side fence).prev=some (raw (i-1)).point
  next : ∀ i < A.length,i+1 < A.length → (clipped (raw i) side fence).next=some (raw (i+1)).point

variable {S : Finset Point} {A : SearchChain S} {side : Bool}

abbrev Tape.cell (t : Tape A side) (i : ℕ) := (t.raw i).point

def Tape.Valid (t : Tape A side) (h : Storage) : Prop := ∀ i < A.length,(t.raw i).Valid h

theorem clipped_point (p : Position) (side : Bool) (gate : Word) : (clipped p side gate).point=p.point := by
  cases side <;> unfold clipped <;> split <;> rfl

theorem Tape.position (t : Tape A side) {i} (hi : i < A.length) : (t.cell i).point=(A.node i).point := by
  simpa only [Position.model,clipped_point] using congrArg Neighbors.point (t.model i hi)

theorem Tape.ordered (t : Tape A side) {i j} (hi : i < A.length) (hj : j < A.length) :
    i < j ↔ (t.cell i).point.1<(t.cell j).point.1 := by rw [t.position hi,t.position hj,A.ordered i hi j hj]

/-- One list per direction. The original source and target addresses are
stored in each row. A bounded first-hit probe implements the represented map. -/
structure Tables (t : Tape A side) (jump : Bypasses) where
  arcs : Bool → List Arc
  fits : ∀ f,(arcs f).length ≤ 12
  value : ∀ i < A.length,∀ f,let raw := targetCell (t.cell i).addr (arcs f)
    raw=(jump side i f).map t.cell ∨ (jump side i f=none ∧ ∃ c,raw=some c ∧
      ∀ k<A.length,if f then (t.cell k).point.1<c.point.1 else c.point.1<(t.cell k).point.1)
  target : ∀ i < A.length,∀ f j,jump side i f=some j → j < A.length ∧ (if f then i < j else j < i)

def getX (q d : Reg) : Code := .seq (load q 0 d) (load d 0 d)

theorem getX_exec {s : Mem} {q d : Reg} {c : Cell} (raw : HasPayload s.heap c) (src : s.reg q=.ptr c.addr) :
    (getX q d).exec s=some ((s.put d (.ptr c.base)).put d (.scalar c.point.1)) := by
  obtain ⟨shell,coords,look,x,_⟩ := raw
  have a := read_exec (d:=d) src shell
  have b := read_exec (s:=s.put d (.ptr c.base)) (b:=d) (d:=d) (by simp [Store.put]) (f:=0) (i:=c.base)
    (x:=.scalar c.point.1) (by simpa only [Store.put,FingerTree.Code.read,look,Option.map_some] using congrArg some x)
  simp [getX,Script.exec,a,b]

def select (f : Bool) (near bound : Reg) : Code :=
  let useNear := assign (.copy near 29)
  let bad := if f then Comparison.less 31 30 else Comparison.less 30 31
  .branch (.equal 29 5) useNear (.seq (getX 29 30) (.seq (getX bound 31) (.branch bad useNear .skip)))

def selected (f : Bool) (near bound : Cell) (jump : Option Cell) : Cell := match jump with
  | none => near
  | some q => if (if f then bound.point.1<q.point.1 else q.point.1<bound.point.1) then near else q

theorem select_exec {s : Mem} {f : Bool} {near bound : Reg} {n b : Cell} {j : Option Cell}
    (ne30 : near≠30) (ne31 : near≠31) (bn30 : bound≠30)
    (nr : s.reg near=.ptr n.addr) (br : s.reg bound=.ptr b.addr) (zero : s.reg 5=.nil)
    (jr : s.reg 29=word j) (bv : HasPayload s.heap b) (jv : ∀ p∈j,HasPayload s.heap p) :
    ∃ t,(select f near bound).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 29=.ptr (selected f n b j).addr ∧ ∀ k,k≠29 → k≠30 → k≠31 → t.reg k=s.reg k := by
  cases j with
  | none =>
    refine ⟨s.put 29 (s.reg near),?_,rfl,by simpa [Store.put,selected] using nr,fun _ ne _ _ => Function.update_of_ne ne ..⟩
    simp [select,Script.exec,Comparison.target,jr,word,zero,assign,Atom.exec,Assignment.eval]
  | some q =>
    let u := (s.put 30 (.ptr q.base)).put 30 (.scalar q.point.1)
    have in_ : s.reg 29=.ptr q.addr := jr
    have a : (getX 29 30).exec s=some u := getX_exec (jv q rfl) in_
    have keep (k : Reg) (ne : k≠30) : u.reg k=s.reg k := (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)
    let v := (u.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
    have c : (getX bound 31).exec u=some v := getX_exec bv ((keep _ bn30).trans br)
    have hold (k : Reg) (n30 : k≠30) (n31 : k≠31) : v.reg k=s.reg k :=
      (Function.update_of_ne n31 ..).trans ((Function.update_of_ne n31 ..).trans (keep k n30))
    have val30 : v.reg 30=.scalar q.point.1 := by simp [v,u,Store.put]
    have val31 : v.reg 31=.scalar b.point.1 := by simp [v,Store.put]
    have near_ := (hold _ ne30 ne31).trans nr
    have eq29 := (hold 29 (by decide) (by decide)).trans in_
    have bad (bad : if f then b.point.1 < q.point.1 else q.point.1 < b.point.1) :
        (select f near bound).exec s=some (v.put 29 (v.reg near)) := by
      cases f <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> simp_all [word,select,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval]
    have good (good : ¬(if f then b.point.1 < q.point.1 else q.point.1 < b.point.1)) :
        (select f near bound).exec s=some v := by
      cases f <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> simp_all [word,select,Script.exec,Comparison.target]
    by_cases h : if f then b.point.1 < q.point.1 else q.point.1 < b.point.1
    · refine ⟨v.put 29 (v.reg near),bad h,rfl,by simpa [selected,h,Store.put] using near_,?_⟩
      exact fun k n29 n30 n31 => (Function.update_of_ne n29 ..).trans (hold k n30 n31)
    · exact ⟨v,good h,rfl,by simpa [selected,h] using eq29,fun k _ n30 n31 => hold k n30 n31⟩

theorem Tables.raw_selected {t : Tape A side} (tbl : Tables t jump) (i f n) (hi : i<A.length) (k) (hk : k<A.length) :
    selected f n (t.cell k) (targetCell (t.cell i).addr (tbl.arcs f))=selected f n (t.cell k) ((jump side i f).map t.cell) := by
  rcases tbl.value i hi f with eq|⟨nil_,c,raw,behind⟩
  · rw [eq]
  · rw [nil_,raw];simp [selected,behind k hk]

theorem selected_index (t : Tape A side) (tbl : Tables t jump) (w : Window) (f : Bool) (hi : w.Inside w.atIndex)
    (cap : w.hi≤A.length) (_can : if f then w.atIndex+1<w.hi else w.lo<w.atIndex) :
    selected f (t.cell (if f then w.atIndex+1 else w.atIndex-1)) (t.cell (if f then w.hi-1 else w.lo))
      ((jump side w.atIndex f).map t.cell) = t.cell (w.move f (jump side w.atIndex f)).atIndex := by
  have h := hi.2.trans_le cap
  have lo : w.lo < A.length := hi.1.trans_lt h
  have roof : w.hi-1 < A.length := by have := hi.2;omega
  cases f with
  | false =>
    cases e : jump side w.atIndex false with
    | none => simp [selected,Window.move]
    | some j =>
      obtain ⟨hj,dir⟩ := tbl.target _ h _ _ e
      have ord : j < w.atIndex := dir
      simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,selected,Window.move,←t.ordered hj lo,ord,and_true]
      by_cases b : j < w.lo <;> simp [b,show (w.lo≤j) ↔ ¬ j<w.lo by omega]
  | true =>
    cases e : jump side w.atIndex true with
    | none => simp [selected,Window.move]
    | some j =>
      obtain ⟨hj,dir⟩ := tbl.target _ h _ _ e
      have ord : w.atIndex < j := dir
      simp only [↓reduceIte,Option.map_some,selected,Window.move,←t.ordered roof hj,ord,true_and]
      have z := hi.2
      by_cases b : w.hi-1 < j <;> simp [b,show j<w.hi ↔ ¬w.hi-1<j by omega]

end DCH.Merger.Physical.BridgeCode
