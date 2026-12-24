module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHold
import Mathlib.Tactic

/-! Pay for the same dispatch program on the active branch and expose the backlink witnesses for further repair. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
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



open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)


open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}


variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}


open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

open EqualityIndex BridgeCode.CertificateDifference

variable {manager : Direct.Active I}

namespace Shortcuts

theorem dispatch_active (e : Equipped c v₀ φ D dir l r A B I start name s.heap)
    (legal : LegalReplace I d p L) (gone : p∉L) (arg : s.reg 0=.ptr (start p))
    (root : s.reg 9=.ptr dir) (packet : Packet D s.heap L (s.reg 1))
    (body : Big) (α : Fin 185 → Word) :
    ∃u : Local,u.heap=s.heap ∧ u.reg 0=.ptr (start p) ∧ u.reg 1=s.reg 1 ∧ u.reg 9=.ptr dir ∧
    ∀t work peak,body.Runs (u.extend α) t work peak →
      (dispatch body).Runs (s.extend α) t (work+18) (max s.size peak) := by
  obtain ⟨u,go,heap,addr,input,home,test⟩ := Init.compareHead_exec e.access.1 arg packet legal
  rw [decide_eq_false gone] at test
  have lifted : (Comparison.equal 6 7).target (u.extend α)=some false := test
  refine ⟨u,heap,addr.trans arg,input,home.trans root,?_⟩
  intro t work peak ran
  have both := Routine.seq_runs 0 ((Init.compareHead.code 0).bank_runs α (Init.compareHead.sound 0 go).1)
    (Routine.branch_runs (P:=Mirror.idle) (Q:=body) lifted ran)
  have sz : u.size=s.size := by simp [PointerMachine.Store.size,heap]
  have bound : Init.compareHead.cost≤16 := by decide
  exact both.mono (by omega) (by change max s.size (max u.size peak)≤_;rw [sz,←max_assoc,max_self])

private theorem dispatch_cost {w b final_ initial rate m : ℕ}
    (bill : w+b+9*final_≤9*initial+rate*(1+m)) :
    w+18+b+9*final_≤9*initial+(rate+18)*(1+m) := by
  rw [Nat.add_mul]
  omega

/-- The guard dispatch precedes the existing tested entry code. Both
comparisons are included in the active branch's payment. -/
theorem moving_runs (eq : c.code.send=Tie.image δ)
    (e : Equipped c v₀ φ D dir l r A B I start name s.heap) (fit : (target_).points⊆c.domain)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃m : Local,∃deck : Deck v₀.core.raw.store φ m.heap d,∃idx : Directory deck,
    ∃u target searched after,∃(land : Landing deck tip_ data_ after) (used : Selected idx land searched)
        (cert : Certified used),
      let work := time d L.length+268+1+WindowCharge used+1+250+1+siteCharge cert+1+(32*used.stations.length+32)+18
      m.heap=s.heap ∧ Sourced idx ∧
      (dispatch (classify δ d)).Runs (s.extend α) (target.extend (saved u α)) work (s.size+14*L.length+44) ∧
      At s u start p bound_ dir L ∧ (∃st : Tested cert target,st.classified) ∧
      9*deck.potential≤deposit (I.left.length+I.right.length) ∧
      work+cert.bill+9*cert.potential≤9*deck.potential+(charge+18)*(1+L.length) := by
  obtain ⟨m,heap,addr,data,home,done_⟩ := dispatch_active e legal gone arg root packet (classify δ d) α
  obtain ⟨access,haveIdx⟩ := e.openAt m.heap (by rw [heap];exact Merger.Physical.Extends.refl _)
  obtain ⟨deck,idx,src⟩ := haveIdx d
  have items : Packet D m.heap L (m.reg 1) := by rw [heap,data];exact packet
  obtain ⟨u,t,searched,after,land,used,cert,run,at_,st,bill⟩ :=
    classify_runs eq e.state e.fits fit e.dis legal gone access idx src.toHeights addr home items α
  have size : m.size=s.size := by simp [PointerMachine.Store.size,heap]
  refine ⟨m,deck,idx,u,t,searched,after,land,used,cert,heap,src,
    (done_ _ _ _ run).mono le_rfl ?_,
    ⟨at_.heap.trans heap,at_.addr,at_.coded,at_.input.trans data,at_.home,at_.test⟩,
    st,funded e.state deck,dispatch_cost bill⟩
  rw [size]
  omega

end Shortcuts

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
