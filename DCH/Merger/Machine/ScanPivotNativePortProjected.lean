module

public import DCH.Merger.Machine.ScanPivotNativePortConcrete
import Mathlib.Tactic

/-! Choose one interpretation across the entire run, including all intermediate credit equalities. The result uses one retained manager, inventory and pointer map per state. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


open History
open RimDelete (packetSize count_delta report_delta visible_count)
variable {links : Table ans.state} {before after : State} {e : Request}
local notation "total_" => RimDelete.count I
local notation "input_" => RimDelete.count before.input

local notation "rate_" => revised Books.rate
local notation "cap_" => enlarge Books.rate
variable {last : Store} {nextBook : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}

variable {X Y : Finset Point} {base end_ : ExtractorMove.Mem}
  {node : ℕ} {cells_ : List Cell} {n_ : ℕ}

open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))

variable {id : ℕ} {q₀ q₁ : Image c} {nextName : Point → ℕ}

inductive Path (c : Specialized.Setting) (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → Image c → (Point → ℕ) → List Request → State → Image c → (Point → ℕ) →
    ℕ → ℕ → Prop
  | nil {s : State} {q : Image c} {name : Point → ℕ}
      (ready : Config D h dir l r s q name) :
      Path c D h dir l r s q name [] s q name 0 (s.heap.keys.card+3*occupied q)
  | cons {s u t : State} {x y z : Image c} {e : Request} {es : List Request} {a b : Local}
      {i time high ticks room : ℕ} {name mid_ last : Point → ℕ}
      (head : Concrete D h dir l r s x name e u y mid_ a b i ticks room)
      (tail : Path c D h dir l r u y mid_ es t z last time high) :
      Path c D h dir l r s x name (e::es) t z last (ticks+time) (max room high)

theorem Executes.finite
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    ∀ᶠ c in arena_,∃(a : c∈bank.paper.base.support) (b : c∈last.paper.base.support),
      phi (image bank c a)=Books.potential bank.paper ∧
      phi (image last c b)=Books.potential last.paper ∧
      Path c D h dir l r before (image bank c a) book.locate jobs
        after (image last c b) nextBook.locate time high := by
  induction run with
  | @nil s bank book valid prior =>
    filter_upwards [credits bank] with c val
    obtain ⟨a,eq⟩ := val
    exact ⟨a,a,eq,eq,by rw [←occupied_eq a];exact .nil (config valid prior a)⟩
  | @cons s u t e es a b i time high bank last book nextBook ans links calls head _ ih =>
    filter_upwards [credits bank,ih] with c val tail
    obtain ⟨first,eq⟩ := val
    obtain ⟨mid_,end_,next,final_,walk⟩ := tail
    exact ⟨first,end_,eq,final_,.cons (head.concrete first mid_ eq next) walk⟩

variable {c₀ : Init.Primed base.heap end_.heap D (inputsAt false X Y) dir cells_}

structure Launch (c : Specialized.Setting) (D : Physical.Directory) (base end_ : ExtractorMove.Mem)
    (node dir l r : ℕ) (X Y : Finset Point) (n : ℕ) (cells_ : List Cell)
    (c₀ : Init.Primed base.heap end_.heap D (inputsAt false X Y) dir cells_)
    (q : Image c) (ticks high : ℕ) : Prop where
  amount : RimDelete.count (inputsAt false X Y)=n
  start : Init.fork.Runs base end_ (170*n+204) (base.size+3*n+4)
  root : JoinLevel.Root end_.heap node dir l r cells_
  hull : JoinVisibility.HullList D end_.heap (X∪Y) cells_
  directory : end_.reg 9=.ptr dir
  left : input base.heap (base.reg 12) (UpperChain X)
  right : input base.heap (base.reg 15) (UpperChain Y)
  projection : ∃(raw : CallResult (Symbolic.Concrete c)) (k : ℕ),
    (Specialized.ops c).create (UpperChain X) (UpperChain Y) raw ∧
    Books.Built c (inputsAt false X Y) raw q.records k ∧ raw.state=q.manager ∧
    (let z := openLinks c q.manager (state end_) (inputsAt false X Y) raw.output
     z.ret=((inputsAt false X Y).visible.map (locate c₀.entries),q.channels) ∧ z.time≤64*n+74) ∧
    ticks=170*n+204+(18*n+12)+(raw.time+k)+(64*n+74) ∧
    high=base.size+(raw.peak+occupied q+64*k)+3*occupied q+300*(1+n)
  ready : Config D base.heap dir c₀.l c₀.r (initial c₀) q (Tie.Book.first (inputsAt false X Y))
  work : ticks+phi q≤totalRate Books.rate*(1+n)
  space : high≤base.size+cap_*(1+n)

theorem Built.project
    (e : Built D base end_ node dir l r X Y n_ cells_ c₀ ans links)
    (m : c∈ans.state.base.support)
    (credit : phi (image ⟨ans.state,links⟩ c m)=Books.potential ans.state) :
    Launch c D base end_ node dir l r X Y n_ cells_ c₀ (image ⟨ans.state,links⟩ c m)
      (cost n_ ans) (launchPeak base n_ ans) := by
  refine ⟨e.amount,e.start,e.root,e.hull,e.directory,e.left,e.right,?_,
    config e.session e.routed m,by rw [credit];exact e.paid.1,e.paid.2⟩
  obtain ⟨t,p,k,all_,time,room⟩ := e.manager
  obtain ⟨_,create⟩ := (all_ c m).1
  have pass := e.channel c m
  rw [←e.amount]
  refine ⟨_,_,create,(all_ c m).2.1,rfl,pass,?_,?_⟩
  · rw [cost,time]
  · rw [launchPeak,room,occupied_eq];rfl
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
