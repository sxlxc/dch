module

public import DCH.Merger.SearchSpineLostTables
public import DCH.Merger.SearchSpineReadGuards
import Mathlib.Tactic

/-! The two fields read at the pivot are exactly the saved inward contacts used by guard search. -/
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

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

variable {lo hi : Point}
open ReverseJobs

open PointerMachine LostEquality

theorem Indexed.lookup {fields : EdgeFields} {regs : LostTables} {nameAt : SiteEnd S T H → ℕ}
    {saved : Word} {i : SiteEnd S T H}
    (ok : Indexed d g fields regs ss rev)
    (live : Resident g ss rev) (geo : Exchange.Geometry S T H K)
    (faces : Faces ss rev fields)
    (edge : if right then DCH.Adjacent (upperVertices T) a b else DCH.Adjacent (upperVertices T) b a)
    (range : b.1∈Icc u.point.1 w.point.1)
    (inner : InnerSpan (UpperChain (discretize T H)) a.1)
    (above : roof (UpperChain S) a.1<roof (UpperChain (discretize T H)) a.1)
    (choice : Choice right ss.certs ss.equalities b.1 a.1 i)
    (slot : WorkingGuard.Slot right ss nameAt b.1 saved) :
    Register ss nameAt saved (regs.moving (a,right)) := by
  have hits_ := ok.moving
  unfold Registered at hits_
  rw [←(read_hits ..).1,live.entries geo faces.moving] at hits_
  have spec := rows_spec _ faces.moving ss right edge range inner above
  cases choice with
  | outside _ sign =>
    rw [slot.1 sign]
    cases e : regs.moving (a,right) with
    | none => exact .empty
    | some k =>
      have mem := (hits_ ⟨a,right,k⟩).mp e
      obtain ⟨⟨pivot,dir,at_⟩,m,eq⟩ := List.mem_map.mp mem
      injection eq with p q _
      change pivot=a at p
      change dir=right at q
      subst pivot dir
      exact False.elim ((spec at_ |>.mp m).1.not_ge sign)
  | inside e inc _ near neg =>
    have mem := (spec e).mpr ⟨lt_of_not_ge neg,near⟩
    have eq : regs.moving (a,right)=some (atGuard w.point e.point) :=
      (hits_ (pointRef w.point ⟨a,right,e⟩)).mpr (List.mem_map_of_mem mem)
    rw [eq]
    exact .full ⟨_,(ss.index _).mp inc,slot.2 e neg near,rfl⟩

theorem Register.eq_of_line {book : StationStore}
    {nameAt : SiteEnd S T H → ℕ} {port : SiteEnd S T H → EndPort}
    {saved : Word} {z z' : Option Ref}
    (ok : Register ss nameAt saved z) (other : Register ss nameAt saved z')
    (line : StationLine book nameAt port ss) : z=z' := by
  cases ok with
  | empty => exact (other.nil rfl).symm
  | full stored =>
    obtain ⟨i,m,v,rfl⟩ := stored
    exact (other.ptr line m v).symm

end Spine
end DCH.Merger.ReversePatch
