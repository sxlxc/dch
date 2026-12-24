module

public import DCH.Merger.Machine.ScanPivotNativePortCreate
import Mathlib.Tactic

/-! Charge the entire construction and the unrestricted mixed history, using a single labelled merger and its original potential throughout. -/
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

def totalRate (r : ℕ) := r+300
def totalSpace (r : ℕ) := enlarge r+12

private theorem born {r n t a vol p : ℕ} (time : t+a≤r*(1+n))
    (peak : p≤r*(1+n)) (space : vol≤r*(1+n)) (s : ℕ) :
    170*n+204+(18*n+12)+t+(64*n+74)+a≤totalRate r*(1+n) ∧
    s+p+3*vol+300*(1+n)≤s+enlarge r*(1+n) := by
  unfold totalRate enlarge
  rw [Nat.add_mul,Nat.add_mul  (7*r),Nat.mul_assoc]
  constructor <;> omega

variable {c₀ : Init.Primed base.heap end_.heap D (inputsAt false X Y) dir cells_}

theorem Built.paid
    (e : Built D base end_ node dir l r X Y n_ cells_ c₀ ans links) :
    cost n_ ans+Books.potential ans.state≤totalRate Books.rate*(1+n_) ∧
    launchPeak base n_ ans≤base.size+cap_*(1+n_) := by
  obtain ⟨rep,_,time,peak⟩ := Books.create_correct c₀.ready.legal e.manager
  have size := Books.live_bound rep
  have eq : 1+(inputsAt false X Y).left.length+(inputsAt false X Y).right.length=1+n_ :=
    (Nat.add_assoc _ _ _).trans (congrArg (1+·) e.amount)
  rw [eq] at size time peak
  exact born time peak size _

private theorem joined {r n t a v u b k s z p q x : ℕ}
    (create : a+v≤totalRate r*(1+n))
    (report : t+b≤v+revised r*u)
    (units : u≤2*n+3*k)
    (size : z≤s+3*n+4)
    (start : p≤s+enlarge r*(1+n))
    (finish : q≤z+x+enlarge r*(1+n+k))
    (volume : x≤n+3*k) :
    a+t+b≤totalRate r*(1+n+u) ∧
    a+t+b≤totalRate r*(1+3*n+3*k) ∧
    max p q≤s+totalSpace r*(1+n+k) := by
  have small : revised r≤totalRate r := by unfold revised totalRate;omega
  have enlarge_ := Nat.mul_le_mul_right u small
  have first : a+t+b≤totalRate r*(1+n+u) := by rw [Nat.mul_add];omega
  have extra := Nat.mul_le_mul_left (enlarge r) (show 1+n≤1+n+k by omega)
  refine ⟨first,first.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  rw [totalSpace,Nat.add_mul]
  omega

theorem Built.total
    (e : Built D base end_ node dir l r X Y n_ cells_ c₀ ans links)
    (run : Executes D base.heap dir c₀.l c₀.r (initial c₀) ⟨ans.state,links⟩
        (Symbolic.table ans.state.base (Tie.Book.first (inputsAt false X Y)))
        jobs after last nextBook calls time high) :
    let k := packetSize jobs
    let u := units (inputsAt false X Y) jobs
    let total := cost n_ ans+time+Books.potential last.paper
    total≤totalRate Books.rate*(1+n_+u) ∧
    total≤totalRate Books.rate*(1+3*n_+3*k) ∧
    max (launchPeak base n_ ans) high≤base.size+totalSpace Books.rate*(1+n_+k) := by
  obtain ⟨units_,volume_⟩ := run.linear
  have peak := run.space
  have amount : RimDelete.count (initial c₀).input=n_ := e.amount
  rw [amount] at units_ volume_ peak
  exact joined e.paid.1 run.paid units_ e.start.output_size e.paid.2 peak volume_
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
