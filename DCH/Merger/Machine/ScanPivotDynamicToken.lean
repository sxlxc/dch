module

public import DCH.Merger.Machine.ScanPivotDynamicFirst
import Mathlib.Tactic

/-! An equal gap token determines the entire activated numeric cursor. Both kinds of descriptors are transported to the updated heap when their address window remains unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open Exchange
variable {table : CandidateTable S} {rs ts : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ}

open TreeSplitter ReverseWing
variable {V W : Finset Point} {H : Finset Shortcut} {other : CandidateTable V}
  {r : Exchange.Record table T G} {z_ : Exchange.Record other W H}
  {later : Storage} {d : Descriptor}

def encode : SearchToken → SearchToken
  | .numeric n c st => .numeric n c st
  | .gap keys closed => .numeric keys.length closed.colors (cursorOf closed)

theorem encode_token {a b : SiteEnd S T G} (c : HeldCell table a b) :
    encode (token c)=numericToken c.active.saved := by
  cases c with
  | payload arc => rfl
  | joined p q read s sep full rows frame keys =>
    exact (searchCast_token (s.same_size keys) s.splitter.colors (cursorOf s.splitter)).symm

theorem Ready.fresh_move {sl : Slice (SiteInput S)} {next : Slice (SiteInput V)}
    (ready : Ready heap xs (.fresh sl) d k) (single : Single d)
    (win : Window later loc next xs) : Ready later xs (.fresh next) d k := by
  cases ready with
  | @ordinary z spent test _ loaded _ =>
    have eq : next.size=sl.size := win.length.symm.trans loaded.2.1
    have tok : numericToken (.fresh sl)=numericToken (.fresh next) := by
      change SearchToken.numeric sl.size (Slice.all sl.size) (State.start _) =
        .numeric next.size (Slice.all next.size) (State.start _)
      rw [eq]
    rw [tok] at loaded ⊢
    exact .ordinary .all_ loaded (all_marks _ win.length)
  | joined => contradiction

theorem ExactRoot.move {ys : List ℕ} (held : ExactRoot heap xs r d k)
    (mem : Memory later loc other ys)
    (same : segmentOf xs r.handle.active.saved.rows=segmentOf ys z_.handle.active.saved.rows)
    (tok : numericToken r.handle.active.saved=numericToken z_.handle.active.saved)
    (edges : Edge r ↔ Edge z_) :
    ExactRoot later ys z_ d k := by
  have win := mem.slice z_.handle.active.frame.backing
  obtain ⟨ready,single⟩ := held
  rw [same] at ready
  refine ⟨?_,single ∘ edges.mpr⟩
  cases ready with
  | suspended h => exact .suspended (h.carry tok win z_.handle.active.valid.2.2.1)
  | boundary eq h => exact .boundary (edges.mp eq) (h.fresh_move (single eq) win)

def Key (r : Exchange.Record table T G) :=
  (r.lo.point,r.hi.point,ReverseWing.token r.handle,signal r.lo,signal r.hi)

theorem Key.projections (eq : Key r=Key z_) :
    r.lo.point=z_.lo.point ∧ r.hi.point=z_.hi.point ∧
    numericToken r.handle.active.saved=numericToken z_.handle.active.saved ∧
    (Edge r ↔ Edge z_) := by
  simp only [Key,Prod.mk.injEq] at eq
  obtain ⟨a,b,t,l,h⟩ := eq
  refine ⟨a,b,?_,by rw [Edge,Edge,l,h]⟩
  rw [←encode_token,←encode_token,t]

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
