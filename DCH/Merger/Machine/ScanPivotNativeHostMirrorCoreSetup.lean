module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorGeometry
import Mathlib.Tactic

/-! Pass an unencoded physical packet through private allocation, finite arithmetic, and the paper's actual PM splice. The output is the bridge scene at which the certificate repair begins. -/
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

namespace Zig.Port.Host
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

namespace Zip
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

namespace Mirror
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

namespace Core

def setup (δ : Tie.Dust) (d : Bool) : Routine 192 9 := .seq 0 (Dye.make δ d) (sourceEntry d)
def setupTime (d : Bool) (n : ℕ) := 283*n+10+1+openTime d n
def time (d : Bool) (n : ℕ) := save.cost+1+setupTime d n
def stage (δ : Tie.Dust) (d : Bool) : Big := .seq 0 (save.code 0) ((setup δ d).bank 3)

theorem setup_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (ok : I.Legal) (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (old : Resident hidden_ φ caller.heap) (arg : caller.reg 0=.ptr bound_)
    (packet : Packet D caller.heap L (caller.reg 1)) :
    ∃v,(setup δ d).Runs caller v (setupTime d L.length) (caller.size+5*L.length+4) ∧
      Nonempty (Opened hidden_ φ caller.heap d tip_ data_ v) := by
  obtain ⟨e,xs,make,data⟩ := coded_packet eq packet d
  obtain ⟨valid,missing,ex,now⟩ := geometry state fits fit ok dis legal gone
  obtain ⟨_,_,st,_⟩ := state
  have core : v₀.core.raw.store.model.Valid := st.ready.2.1
  obtain ⟨v,run,post⟩ := perform core.bridge core.eqs old valid missing ex now data arg
  rw [List.length_map] at run
  exact ⟨v,(Routine.seq_runs 0 make run).mono le_rfl (by omega),post⟩

theorem stage_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (ok : I.Legal) (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (old : Resident hidden_ φ s.heap) (at_ : At s m₀ start p bound_ dir L)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃v,(stage δ d).Runs (m₀.extend α) (v.extend (saved m₀ α))
        (time d L.length) (s.size+5*L.length+4) ∧
      Nonempty (Opened hidden_ φ s.heap d tip_ data_ v) := by
  have first : save.exec (m₀.extend α)=some (shelve (m₀.extend α)) := rfl
  have heap : (posted m₀ α).heap=s.heap := at_.heap
  have input : (posted m₀ α).reg 1=s.reg 1 := at_.input
  obtain ⟨v,run,post⟩ := setup_runs (caller:=posted m₀ α) (D:=D) eq state fits fit ok dis legal gone
    (by rw [heap];exact old) at_.coded (by rw [heap,input];exact packet)
  have middle := (setup δ d).bank_runs (saved m₀ α) run
  unfold saved posted at middle
  rw [PointerMachine.Store.extend_base] at middle
  have all := Routine.seq_runs 0 (save.sound 0 first).1 middle
  have sz : (m₀.extend α).size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  rw [heap] at post
  refine ⟨v,all.mono le_rfl ?_,post⟩
  change max (m₀.extend α).size ((m₀.extend α).size+5*L.length+4)≤s.size+5*L.length+4
  omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
