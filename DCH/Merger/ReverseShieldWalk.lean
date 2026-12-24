module

public import DCH.Merger.ReverseWingRead
public import DCH.Merger.ReestablishMarginSource
import Mathlib.Tactic

/-! Access the updated shield through the old guard's stored crossing.
Spacing bounds the pointer walk in either direction. The same cursor
feeds both adjacent intervals, even when the old equality disappears. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter Reestablish
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "N" => PointCertificate T S K
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "R" => discretize S K
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {source : CandidateTable V} {v : SpliceView} {d : Bool} {x lo hi : ℝ}
  {p q : SiteEnd T S K} {s : HeldSites tab p q} {work : ℕ} {es : List (PhaseEvent T S K)}

abbrev GuardAccess := Point → Option (List Point × List Point)

def GuardAccess.Valid (read : GuardAccess) (S V : Finset Point) (G K : Finset Shortcut) : Prop :=
  ∀g : EdgeEquality S V G,∃c : Cursor (UpperChain (discretize S K)) g.point.1,
    read g.point=some (c.before,c.after)

/-- The cursor is represented by the two adjacent list handles. Each
thread stops at the first row outside the interval. The unvisited
prefix and suffix are unchanged. -/
inductive ShieldWalk (read : GuardAccess) (guard : Point) (x : ℝ) :
    Bool → Cursor D x → ℕ → Prop
  | left (old : Cursor D guard.1) (loaded : read guard=some (old.before,old.after))
      (next : Cursor D x)
      (stop : next.before.head?=(old.collect x guard.1).previous)
      (after : next.after=(old.collect x guard.1).middle++old.after) :
      ShieldWalk read guard x false next ((old.collect x guard.1).work+6)
  | right (old : Cursor D guard.1) (loaded : read guard=some (old.before,old.after))
      (next : Cursor D x)
      (stop : next.after.head?=(old.collect guard.1 x).following)
      (before : next.before=(old.collect guard.1 x).middle.reverse++old.before) :
      ShieldWalk read guard x true next ((old.collect guard.1 x).work+6)

variable {read : GuardAccess} {guard : EdgeEquality S V G}

private theorem cursor_parts {c : Cursor D x} {P Q : List Point}
    (eq : D=P++Q) (l : ∀z∈P,z.1≤x) (r : ∀z∈Q,x<z.1) :
    c.before=P.reverse ∧ c.after=Q := by
  have same : P=c.before.reverse := by
    have test (A B : List Point) (s : D=A++B) (small : ∀z∈A,z.1≤x) (big : ∀z∈B,x<z.1) :
        List.takeWhile (fun p => decide (p.1≤x)) D=A := by
      refine (congrArg (List.takeWhile (fun p => decide (p.1≤x))) s).trans ?_
      clear s
      induction A with
      | nil =>
        cases B with
        | nil => rfl
        | cons z zs => simp [(big z List.mem_cons_self).not_ge]
      | cons z zs ih =>
        have h := small z List.mem_cons_self
        simp [h,ih (fun y m => small y (.tail _ m))]
    exact (test _ _ eq l r).symm.trans (test _ _ c.repr (by simpa using c.lower) c.upper)
  rw [same] at eq
  exact ⟨by rw [same,List.reverse_reverse],List.append_cancel_left (c.repr.symm.trans eq)⟩

theorem GuardAccess.Valid.left (valid : read.Valid S V G K)
    (lt : x≤guard.point.1) (bound : closedColumns D x guard.point.1≤16) :
    ∃(next : Cursor D x) (time : ℕ), ShieldWalk (S:=S) (K:=K) read guard.point x false next time ∧ time≤103 := by
  obtain ⟨c,loaded⟩ := valid guard
  let b := c.collect x guard.point.1
  obtain ⟨P,Q,shape,prev,_,small,big,middle,len,cost⟩ :=
    c.collect_spec (lo:=x) (hi:=guard.point.1) ⟨lt,le_rfl⟩ (upperChain_increasing R)
  have low (z : Point) (m : z∈P++b.middle) : z.1≤guard.point.1 :=
    (List.mem_append.mp m).elim (fun h => (small z h).trans lt) (fun h => (middle z h).2)
  have high (z : Point) (m : z∈b.middle++Q) : x<z.1 :=
    (List.mem_append.mp m).elim (fun h => (middle z h).1) (fun h => lt.trans_lt (big z h))
  have eq := (cursor_parts (c:=c) shape low big).2
  let next : Cursor D x := ⟨P.reverse,b.middle++Q,by rw [List.reverse_reverse,←List.append_assoc];exact shape,
    by simpa using small,high⟩
  have part : next.before.head?=b.previous := by rw [prev];exact List.head?_reverse
  have sub := open_le_closed D x guard.point.1
  exact ⟨next,_,.left c loaded next part (by rw [eq]),by omega⟩

theorem GuardAccess.Valid.right (valid : read.Valid S V G K)
    (lt : guard.point.1≤x) (bound : closedColumns D guard.point.1 x≤16) :
    ∃(next : Cursor D x) (time : ℕ), ShieldWalk (S:=S) (K:=K) read guard.point x true next time ∧ time≤103 := by
  obtain ⟨c,loaded⟩ := valid guard
  let b := c.collect guard.point.1 x
  obtain ⟨P,Q,shape,_,following,small,big,middle,len,cost⟩ :=
    c.collect_spec (lo:=guard.point.1) (hi:=x) ⟨le_rfl,lt⟩ (upperChain_increasing R)
  have low (z : Point) (m : z∈P++b.middle) : z.1≤x :=
    (List.mem_append.mp m).elim (fun h => (small z h).trans lt) (fun h => (middle z h).2)
  have high (z : Point) (m : z∈b.middle++Q) : guard.point.1<z.1 :=
    (List.mem_append.mp m).elim (fun h => (middle z h).1) (fun h => lt.trans_lt (big z h))
  have eq := (cursor_parts (c:=c) (shape.trans (List.append_assoc _ _ _)) small high).1
  let next : Cursor D x := ⟨(P++b.middle).reverse,Q,by rw [List.reverse_reverse];exact shape,
    fun a m => low _ (List.mem_reverse.mp m),big⟩
  have sub := open_le_closed D guard.point.1 x
  exact ⟨next,_,.right c loaded next following.symm (by rw [eq];exact List.reverse_append),by omega⟩

end DCH.Merger.Historical
