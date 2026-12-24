module

public import DCH.Merger.Machine.ReplaceSymbolicPalette

import Mathlib.Tactic

/-! A finite heap of tagged payloads and ordinary pointers. The image operation defines a representation relation on allocated rows. Cursor operations receive this heap directly and never evaluate its interpretation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
variable {D E : Finset Payload} {a b : Payload}

open FingerTree.Code SourceSplice
open BridgeCode (Position Directory Arc targetCell firstArc clipped selected)
variable {q : Cell} {h : Storage}

structure Record where
  field : Fin 9 → Option ℕ
  label : Payload

abbrev Heap := Finmap (fun _ : ℕ => Record)

def lookup (m : Heap) (i : ℕ) (j : Fin 9) := (m.lookup i).bind fun r => r.field j

def label (m : Heap) (i : ℕ) := ((m.lookup i).map Record.label).getD (Payload.raw (0,0))

def fetch (m : Heap) (i : ℕ) := label m ((lookup m i 0).getD 0)

def ptr : Word → Option ℕ
  | .ptr a => some a
  | _ => none

def record (name : Point → Payload) (r : Fin 9 → Word) : Record :=
  ⟨fun i => ptr (r i),match r 0,r 1 with
    | .scalar x,.scalar y => name (x,y)
    | _,_ => Payload.raw (0,0)⟩

def image (h : Storage) (name : Point → Payload) : Heap :=
  Finmap.keysLookupEquiv.symm ⟨⟨h.keys,fun i => (h.lookup i).map (record name)⟩,
    fun i => by simp [Finmap.lookup_isSome,Finmap.mem_keys]⟩

structure Mirrors (m : Heap) (h : Storage) (D : Finset Payload) (s : Setting) : Prop where
  keys : m.keys=h.keys
  link : ∀i f w,FingerTree.Code.read h i f=some w → lookup m i f=ptr w
  payload : ∀q,HasPayload h q → q.point∈D.image (point s) →
    fetch m q.addr∈D ∧ point s (fetch m q.addr)=q.point

theorem realizes (h : Storage) (D : Finset Payload) (s : Setting) :
    ∃m,Mirrors m h D s := by
  let name := fun p : Point => if ok : p∈D.image (point s) then
    (Finset.mem_image.mp ok).choose else Payload.raw p
  have follow (i f w) (got : FingerTree.Code.read h i f=some w) :
      lookup (image h name) i f=ptr w := by
    obtain ⟨r,hr,hrf⟩ := FingerTree.Code.fetch got
    simp [lookup,image,hr,record,hrf]
  refine ⟨image h name,by simp [image],follow,?_⟩
  intro q base here
  obtain ⟨links,r,hr,x,y⟩ := base
  rw [fetch,follow _ _ _ links]
  have eq : label (image h name) q.base=name q.point := by
    simp [label,image,hr,record,x,y]
  change label (image h name) q.base∈D ∧ point s (label (image h name) q.base)=q.point
  rw [eq,show name q.point=(Finset.mem_image.mp here).choose from dite_eq_left here]
  exact (Finset.mem_image.mp here).choose_spec

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
