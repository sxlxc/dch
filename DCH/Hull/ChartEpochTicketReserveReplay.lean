module

public import DCH.Hull.ChartEpochTicketReserveOnce
import Mathlib.Tactic

/-! Replay a duplicate-free live roster through the public insertion interface. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift hiding Host logical
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

namespace Replay
set_option maxRecDepth 6000

variable {cur : Word} {budget cr : ℕ}

def unit (hs : Merger.Spec ops rep φ C) (j : ℕ) := shift+price hs j false+10

theorem unit_bound (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j,unit hs j≤C*(j+1) := by
  obtain ⟨c,h⟩ := insertPrice_linear measured hs
  refine ⟨688*c+(shift+176),fun j => ?_⟩
  have := h j
  simp only [unit,price,tariff,Bool.false_eq_true,↓reduceIte]
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_succ (shift+176)]
  omega

theorem input_ok (s : Home) (p : Point) : Argument (K:=regs) (input s p) p := by
  change Function.update (Function.update s.reg (1 : Fin slots) (.scalar p.1)) 2 (.scalar p.2) 1=Word.scalar p.1 ∧
    Function.update (Function.update s.reg (1 : Fin slots) (.scalar p.1)) 2 (.scalar p.2) 2=Word.scalar p.2
  rw [Function.update_of_ne (show (1 : Fin slots) ≠ 2 by decide),Function.update_self]
  exact ⟨rfl,Function.update_self ..⟩

theorem restore_runs (big : 256≤j) (head_ : Word)
    (old : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (es : Entries (Arena.project (Arena.project caller)) cur ps)
    (once : ps.Nodup) (away : ∀p∈ps,p∉S)
    (room : Within j (count+ps.length))
    (lim : budget+2*ps.length≤2^(j+1)) :
    ∃t w next credit,
      restore.Runs (home.extend (stream head_ cur)) (t.extend (closed head_)) w (home.size+w) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j (count+ps.length) (budget+2*ps.length) (ps.toFinset ∪ S) credit (localCore t next) ∧
      w+credit≤cr+unit hs j*ps.length+5 := by
  induction ps generalizing cur home region S cr count budget with
  | nil =>
    change cur=.nil at es
    subst cur
    exact ⟨home,5,region,cr,(finished ..).mono le_rfl (by omega),join,dis,by simpa,by simp [add_comm]⟩
  | cons p ps ih =>
    rw [List.length_cons] at room lim
    obtain ⟨off,nd⟩ := List.nodup_cons.mp once
    have seen (i) (mem : i∈caller) : home.heap.lookup i=caller.lookup i := by
      rw [join,Finmap.lookup_union_right (show i∉region from fun h => dis _ h mem)]
    obtain ⟨tail,scan,more_,ne⟩ := fetch_runs head_ seen es
    have ready := old.unchanged (scrub_argument home p)
    obtain ⟨v,next,fee,w,ins,heap,sep,post,paid⟩ := ready.modify (d₀:=false)
      big join dis (input_ok home p) (away _ List.mem_cons_self)
      (by omega) (room.weaken (by change count+1≤_;omega))
    change Model hs j (count+1) (budget+2) (Insert.insert p S) fee (localCore v next) at post
    have sep' (x : Point) (hx : x∈ps) : x∉Insert.insert p S := by
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨fun e => off (e ▸ hx),away x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨t,m,out,credit,rest,eq,apart,fresh_,debit⟩ :=
      ih post heap sep more_ nd sep' (room.weaken (by omega)) (by omega)
    have size : home.size=region.keys.card+caller.keys.card := by
      obtain ⟨a,past,cap,fee,R,n,active,_⟩ := old
      exact (enter_frame active join dis).2.2
    rw [←size,Nat.add_assoc home.size] at ins
    refine ⟨t,shift+18*(38*w+9)+10+m,out,credit,step head_ ne scan ins rest (by omega),
      eq,apart,?_,?_⟩
    · rw [List.length_cons,List.toFinset_cons,
        show count+(ps.length+1)=count+1+ps.length by omega,
        show budget+2*(ps.length+1)=budget+2+2*ps.length by omega,
        show Insert.insert p ps.toFinset ∪ S=ps.toFinset ∪ Insert.insert p S by
          ext x; simp only [Finset.mem_insert,Finset.mem_union];tauto]
      exact fresh_
    rw [List.length_cons,Nat.mul_succ (unit hs j)]
    unfold unit at *
    omega

end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
