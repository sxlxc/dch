module

public import DCH.Merger.Machine.ScanPivotNativeMemoInvoice
import Mathlib.Tactic

/-! The machine chooses whether to look up a contact by reading ownership of the current anchor. An anchor on the untouched source uses the existing edited-side bound. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f F : Mate} {cold_ : List Point}

def optional (d : Bool) : Routine 10 9 :=
  .seq 0 ((load 1 (SharedHandle.side d) 3).code 0)
    (.branch (.equal 3 0) Tangent.halt boundedLookup)

theorem optional_runs (path : Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (old : Law J f) (tab : Table s.heap J loc f) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (prefixOf J d g U L V) y) :
    ∃t,(optional d).Runs s t (450+180*cold_.length) s.size ∧ Opened s t J loc left P y F := by
  obtain ⟨val,read,owner⟩ := Mark.members st y seed.site.visible d
  let m := s.put 3 val
  have a : (load 1 (SharedHandle.side d) 3).exec s=some m := load_exec arg.cur (heap ▸ read)
  have test : (Comparison.equal 3 0).target m=some (decide (d=g)) := by
    by_cases same : d=g
    · have none_ : val=.nil := by
        by_contra ne
        exact distinct seed.site.dis (show y∈J.side g from same ▸ owner.mp ne) seed.site.own_y rfl
      simp [Comparison.target,m,Store.put,arg.zero,same,none_]
    · have opp : d=(!g) := by cases d <;> cases g <;> simp_all
      have ne : val≠.nil := owner.mpr (opp ▸ seed.site.own_y)
      simp [Comparison.target,m,Store.put,arg.zero,same,ne]
  have first := ((load 1 (SharedHandle.side d) 3).sound 0 a).1
  have cost : (load 1 (SharedHandle.side d) 3 : Small).cost≤3 := by cases d <;> decide
  have size : m.size=s.size := rfl
  have stay : Stayed s m := ⟨rfl,rfl,rfl⟩
  have atM : Zig.Args m loc left (prefixOf J d g U L V) y := ⟨arg.zero,arg.cur,arg.cand,arg.base⟩
  cases path with
  | direct same =>
    rw [decide_eq_true same] at test
    have tiny : Tangent.halt.Runs m m 0 m.size := ((.skip : Small).sound 0 (s:=m) (t:=m) rfl).1
    have go := Routine.branch_runs (Q:=boundedLookup) test tiny
    exact ⟨m,(Routine.seq_runs 0 first go).mono (by omega) (by simp [size]),stay,atM,Writes.refl _,tab⟩
  | consult diff plan =>
    rw [decide_eq_false diff] at test
    have site := seed.site
    simp only [prefixOf,diff,↓reduceIte] at atM site
    obtain ⟨t,run,op⟩ := bounded_runs plan old (s:=m) tab site st heap atM
    have go := Routine.branch_runs (P:=Tangent.halt) test run
    exact ⟨t,(Routine.seq_runs 0 first go).mono (by omega) (by simp [size]),stay.trans op.kept,
      op.args,op.body,op.table⟩

def preamble (d : Bool) : Routine 10 9 :=
  .seq 0 ((Trim.setup d).code 0) (.seq 0 (optional d) (yes.code 0))

theorem preamble_runs (path : Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail)
    (old : Law J f) (tab : Table s.heap J loc f) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (base : s.reg 4=Publish.encode loc left.getLast?) (root : s.reg 9=.ptr dir)
    (link : Link w.heap loc V (s.reg 8)) :
    ∃t,(preamble d).Runs s t (500+180*cold_.length) s.size ∧ t.reg 2=.nil ∧
      Zig.Args t loc left P y ∧ t.reg 9=s.reg 5 ∧ Writes w.heap t.heap J loc ∧ Table t.heap J loc F := by
  obtain ⟨m,first,fr,me,cand⟩ := select_exec st heap seed split cur nil_ root link
  let b := (((m.put 9 (m.reg 5)).put 5 (m.reg 4)).put 4 (m.reg 7)).put 2 .nil
  have ev : (Trim.setup d).exec s=some b := by rw [Trim.setup,Script.exec,first];rfl
  have start := (Trim.setup d).sound 0 ev
  have eq : b.heap=s.heap := fr.heap
  obtain ⟨u,act,opened⟩ := optional_runs path seed old (s:=b) (eq ▸ tab) st (eq.trans heap)
    ⟨(fr.preserved 0 (by decide)).trans nil_,me.trans cur,cand,(fr.preserved 4 (by decide)).trans base⟩
  have stop_ := (yes.sound 0 (s:=u) (t:=u.put 2 .nil) rfl).1
  have go := Routine.seq_runs 0 start.1 (Routine.seq_runs 0 act stop_)
  have sz : u.size=b.size := congrArg Finset.card opened.body.size
  have cost : (Trim.setup d).cost+yes.cost≤48 := by cases d <;> decide +kernel
  rw [sz,start.2] at go
  exact ⟨u.put 2 .nil,go.mono (by omega) (by simp),rfl,
    ⟨opened.args.zero,opened.args.cur,opened.args.cand,opened.args.base⟩,
    opened.kept.far_.trans (fr.preserved 5 (by decide)),(eq.trans heap) ▸ opened.body,opened.table⟩

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
