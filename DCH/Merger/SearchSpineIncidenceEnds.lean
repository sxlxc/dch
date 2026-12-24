module

public import DCH.Merger.SearchSpineIncidence
import Mathlib.Tactic

/-! Only the two outer signals of a reverse streak survive
the tests on its incident records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

variable {fields : Ref → EndRow} {ptr : Ref} {right : Bool} {terminal : Point}
local notation "hits_" => LostEquality.Entry Links.Ref

def endHits (g : Store) (fields : Ref → EndRow) (terminal : Point) (right : Bool)
    (i : SiteEnd T S K) : List hits_ :=
  if (signal i).crossing then faceHit g fields right (atGuard terminal i.point) else []

theorem interval_hits (line : Line a b xs) (valid : Valid g xs)
    (s : HeldSites tab p q)
    (sub : (tokens s).map ready⊆xs) (wide : p.point.1<q.point.1)
    (no : ∀z : SiteEnd T S K,z.point.1∈Ioo p.point.1 q.point.1 → (signal z).crossing=false) :
    ((tokens s).map ready).flatMap (hits g fields)=
      endHits g fields b true p ++ endHits g fields b false q := by
  induction s with
  | done => exact wide.false.elim
  | @step i j k cell tail ih =>
    let x : Slot := ready (i.point,j.point,token cell,signal i,signal j)
    have m : x∈xs := sub List.mem_cons_self
    have hop := (next_guard valid.chain line m).1
    rw [line.ref_eq m] at hop
    have eq : hits g fields x=endHits g fields b true i ++ endHits g fields b false j := by
      rw [hits,hop,←line.ref_eq m]
      rfl
    change hits g fields x ++ ((tokens tail).map ready).flatMap (hits g fields)=_
    rw [eq]
    by_cases lt : j.point.1<k.point.1
    · have small := no j ⟨cell.order.1,lt⟩
      rw [ih (fun _ m => sub (.tail _ m)) lt
        (fun z pos => no z ⟨cell.order.1.trans pos.1,pos.2⟩)]
      simp only [endHits,small,Bool.false_eq_true,↓reduceIte,List.append_nil,List.nil_append]
    · cases tail with
      | done => exact List.append_nil _
      | step next rest => exact (lt (next.order.1.trans_le rest.order)).elim

def pointRef (b : Point) (v : LostEquality.Entry (EdgeEquality S T H)) : hits_ :=
  ⟨v.pivot,v.right,atGuard b v.contact.point⟩

def indexedFaces (fields : Ref → EndRow) (b : Point) (e : EdgeEquality S T H) :=
  (fields (atGuard b e.point)).pair

theorem left_hit (facing : Facing e (indexedFaces fields b e))
    (lim : Limit T e.point.1 f.point.1 f.point.1 (edgeLimit g true (atGuard b e.point)).ret) :
    faceHit g fields true (atGuard b e.point)=
    (writeLeft e f (indexedFaces fields b e)).map (pointRef b) := by
  let face := fields (atGuard b e.point)
  let other : EndRow := ⟨0,f.point.1,none⟩
  have eq := local_exact (f:=f) (face:=face) (other:=other) (right:=true) rfl facing lim
  rw [faceHit,eq]
  change _= (writeLeft e f face.pair).map _
  cases h : face.edge with
  | none => simp [destination,EndRow.inside,EndRow.pair,h,writeLeft]
  | some lr =>
    by_cases ok : lr.2.point.1<f.point.1 <;>
      simp [destination,EndRow.inside,EndRow.outside,accepted,EndRow.pair,h,writeLeft,pointRef,other,ok]

theorem right_hit (facing : Facing f (indexedFaces fields b f))
    (lim : Limit T e.point.1 f.point.1 e.point.1 (edgeLimit g false (atGuard b f.point)).ret) :
    faceHit g fields false (atGuard b f.point)=
    (writeRight e f (indexedFaces fields b f)).map (pointRef b) := by
  let face := fields (atGuard b f.point)
  let other : EndRow := ⟨0,e.point.1,none⟩
  have eq := local_exact (f:=e) (face:=face) (other:=other) (right:=false) rfl facing lim
  rw [faceHit,eq]
  change _= (writeRight e f face.pair).map _
  cases h : face.edge with
  | none => simp [destination,EndRow.inside,EndRow.pair,h,writeRight]
  | some lr =>
    by_cases ok : e.point.1<lr.1.point.1 <;>
      simp [destination,EndRow.inside,EndRow.outside,accepted,EndRow.pair,h,writeRight,pointRef,other,ok]

end Spine
end DCH.Merger.ReversePatch
