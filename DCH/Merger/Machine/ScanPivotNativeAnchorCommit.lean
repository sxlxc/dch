module

public import DCH.Merger.Machine.ScanPivotNativeAnchorSeed
import Mathlib.Tactic

/-! Select a starting contact from two pair records, an incoming bridge, or the source header. No global opposing scan is necessary at a new run. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}
def seed (g : Bool) : Small :=
  .seq stage (.seq (front g) (.seq pack (.seq (prefer 5) (prefer 1))))

theorem seed_exec (g : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f) (hp : p∈I.points) (hy : y∈I.points)
    (cut : I.visible=left++p::right) (ne : y≠p)
    (link : FingerTree.Code.read w.heap (loc p) 5=some (Publish.encode loc (mixed I left.getLast? p)))
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y)) :
    ∃t,(seed g).exec s=some t ∧ t.heap=s.heap ∧ t.reg 9=s.reg 1 ∧
      Glide.State t loc p y (cursor (seeded I f left p) p y (I.side g)) := by
  let a := (s.put 5 (s.reg 0)).put 0 .nil
  let b := a.put 7 (Publish.encode loc (mixed I left.getLast? p <|> (I.side g).head?))
  let c := ((b.put 9 (b.reg 1)).put 1 (b.reg 4)).put 4 (b.reg 7)
  have ev : stage.exec s=some a := rfl
  have go : (front g).exec a=some b := front_exec (s:=a) g st heap root rfl arg link
  have put : pack.exec b=some c := rfl
  have init : Glide.State c loc p y (mixed I left.getLast? p <|> (I.side g).head?) := ⟨rfl,next_,rfl,arg⟩
  obtain ⟨m,cmp,eq,keep,at_⟩ := prefer_exec (s:=c) st heap law tab init hp init.base (by decide) (by decide)
  obtain ⟨t,cmp',eq',stay,end_⟩ := prefer_exec st (eq.trans heap) law (eq ▸ tab)
    at_ hy at_.cur (by decide) (by decide)
  refine ⟨t,?_,eq'.trans eq,?_,?_⟩
  · simp only [seed,Script.exec,ev,go,put,cmp,cmp',Option.bind_some]
  · exact stay.far_.trans keep.far_
  · unfold cursor
    rw [seeded_p cut,seeded_y ne]
    cases eq : prior f p <;> simp only [eq] at end_ <;> exact end_


def commit (g : Bool) : Routine 10 9 :=
  .seq 0 ((seed g).code 0) (.seq 0 (ahead g) (.seq 0 (remember.code 0) (Glide.restore.code 0)))

theorem commit_runs (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y))
    (hp : p∈I.visible) (hy : y∈I.visible) (cut : I.visible=left++p::right) (ne : y≠p)
    (link : FingerTree.Code.read w.heap (loc p) 5=some (Publish.encode loc (mixed I left.getLast? p)))
    (init : Start (I.side g) (seeded I f left p) p y)
    (path : Glide.Route I g y (cursor (seeded I f left p) p y (I.side g)) R j) :
    ∃t,(commit g).Runs s t (320+150*j) s.size ∧ Installed s t I loc (enroll f (target R y) y) := by
  obtain ⟨b,ev,eq,saved,at_⟩ := seed_exec g st heap law tab
    (upperVertices_subset _ (mem_upperChain.mp hp)) (upperVertices_subset _ (mem_upperChain.mp hy))
    cut ne link arg root next_
  obtain ⟨c,body,same,stay,hit⟩ := path.runs st (eq.trans heap) hy at_ init.members
  have cap := (path.support hy st.legal init rfl).1
  obtain ⟨out,put,keep,pos,frame,book⟩ :=
    remember_exec law (by rw [same,eq];exact tab : Table c.heap I loc f) cap hy hit
  rw [same,eq] at frame
  have current : out.reg 5=.ptr (loc p) := pos.base
  have old := keep.far_.trans (stay.far_.trans saved)
  have dir_ : FingerTree.Code.read out.heap (loc p) 8=some (.ptr dir) :=
    (frame.frame _ _ (by decide)).trans (heap ▸ (st.refs _ (st.mem_visible hp)).2.2.1)
  let e := (out.put 0 (out.reg 5)).put 1 (out.reg 9)
  let t := e.put 9 (.ptr dir)
  have last : (load 0 8 9).exec e=some t := load_exec (i:=loc p) current dir_
  have start_ : (ops [.assignment (.copy 5 0),.assignment (.copy 9 1)]).exec out=some e := rfl
  have end_ : Glide.restore.exec out=some t := by simp only [Glide.restore,Script.exec,start_,Option.bind_some,last]
  have fee : (seed g).cost+remember.cost+Glide.restore.cost+178≤320 := by cases g <;> decide +kernel
  have run := Routine.seq_runs 0 ((seed g).sound 0 ev).1
    (Routine.seq_runs 0 body (Routine.seq_runs 0 (remember.sound 0 put).1 (Glide.restore.sound 0 end_).1))
  have sb : b.size=s.size := by simp [Store.size,eq]
  have sc : c.size=s.size := by simp [Store.size,same,eq]
  have so : out.size=s.size := congrArg Finset.card frame.size
  exact ⟨t,run.mono (by omega) (by simp [sb,sc,so]),current.trans arg.symm,old,root.symm,frame,book⟩


end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
