module

public import DCH.Merger.SearchSpineSample
public import DCH.Merger.Machine.SourceFaceRegistry
import Mathlib.Tactic

/-! The old station line is a proof of the meaning of the shared fields. Each numeric guard name aliases a single live slot or the terminal header. -/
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
open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {e : EdgeEquality S T H} {g : Store} {i j : SiteEnd S T H}
  {cache : Cache} {d : Bool} {pos : Point → ℕ} {seed : StationSeed}
  {frame : EndRow} {ref₀ : Ref}

open PointerMachine
variable {pub faces : Point → EndRow} {ids : Markers} {sel : Point → ℕ}
  {book : StationStore} {nameAt : SiteEnd S T H → ℕ} {port : SiteEnd S T H → EndPort}

structure Projection (ss : Sites table u w) (leads : Leads) (g : Store)
    (d : Bool) (sel : Point → ℕ) (pub faces : Point → EndRow)
    (book : StationStore) (nameAt : SiteEnd S T H → ℕ) : Prop where
  valid : leads.Valid ss (endPort (guardOf d sel (sharedOwners pub)) (publicEvent (sharedOwners pub)) faces)
  addresses : ∀i∈u::ss.records,Alias ss nameAt g (.ptr (nameAt i)) (address w.point i)
  same : SameSeeds ss nameAt book leads.seed
  guard : ∀e : EdgeEquality S T H,
    Alias ss nameAt g (.ptr (faces e.point).addr) (atGuard w.point e.point)

theorem project_fields (ok : Exchange.Ready ss rev) (live : Resident g ss rev)
    (seen : Labelled ss ids pub) (stored : Cached d g cache ss rev)
    (rank : Ranks S pos) (line : StationLine book nameAt port ss)
    (named : ∀e : EdgeEquality S T H,nameAt (.equality e)=(faces e.point).addr)
    (sel : Point → ℕ) :
    Projection ss (project g cache ids w.point pos sel faces) g d sel pub faces book nameAt := by
  refine ⟨?_,fun i m => alias_of line live m rfl,?_,?_⟩
  · intro i m
    obtain ⟨z,hz⟩ := station line m
    have read_ := sample_read ok live seen stored rank m hz.seed sel faces
    exact ⟨z.seed,congrArg Prod.fst read_,hz.seed,congrArg Prod.snd read_⟩
  · intro i m
    obtain ⟨z,hz⟩ := station line m
    rw [hz.read_]
    exact congrArg Prod.fst (sample_read ok live seen stored rank m hz.seed sel faces)
  · intro e
    obtain ⟨f,mem,eq⟩ := ClipAccess.recorded_face (e:=e) (site:=ss)
      ok.geometry.front ok.domain ok.geometry.gp ok.geometry.dis (ok.covers e)
    rw [←eq]
    exact alias_of line live mem (congrArg Word.ptr (named f).symm)

end Spine
end DCH.Merger.ReversePatch
