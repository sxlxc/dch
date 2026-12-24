module

public import DCH.Merger.SearchSpinePinNames
public import DCH.Merger.Machine.StationLoad
import Mathlib.Tactic

/-! The seed stream is read by following the same links as the guard
search. The specification directory is used only to identify the seed
fields at aliased addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

abbrev SeedFields := Ref → Option StationSeed

def SameSeeds (site : Sites table u w) (nameAt : End → ℕ) (book : StationStore) (read_ : SeedFields) :=
  ∀i∈u::site.records, read_ (address w.point i)=(book (nameAt i)).map StationNode.seed

theorem same_seeds (site : Sites table u w) (nameAt : End → ℕ) (book : StationStore) :
    ∃read_, SameSeeds site nameAt book read_ := by
  have value (l : Ref) : ∃v, ∀i∈u::site.records,
      address w.point i=l → v=(book (nameAt i)).map StationNode.seed := by
    by_cases hit : ∃i∈u::site.records,address w.point i=l
    · obtain ⟨i,m,eq⟩ := hit
      refine ⟨(book (nameAt i)).map StationNode.seed,fun j mj same => ?_⟩
      have x : Hosts site nameAt (.ptr (nameAt i)) l := ⟨i,m,rfl,eq.symm⟩
      have y : Hosts site nameAt (.ptr (nameAt j)) l := ⟨j,mj,rfl,same.symm⟩
      rw [Word.ptr.inj (x.injective y)]
    · exact ⟨none,fun i m eq => (hit ⟨i,m,eq⟩).elim⟩
  obtain ⟨read_,ok⟩ := Classical.axiomOfChoice value
  exact ⟨read_,fun i m => ok _ i m rfl⟩

/-- Each step tests the stop address, follows one link, reads the
three seed fields, and allocates and links a result cell. -/
def walkSeeds (g : Store) (read_ : SeedFields) (stop : Ref) :
    ℕ → Ref → TimeM ℕ (Option (List StationSeed))
  | 0,cur => do
    TimeM.tick 8
    pure (if cur=stop then some [] else none)
  | fuel+1,cur => do
    if cur=stop then
      TimeM.tick 8
      pure (some [])
    else
      TimeM.tick 16
      let next := g.next cur
      let some seed := read_ next | return none
      let later ← walkSeeds g read_ stop fuel next
      pure (later.map (seed::·))

variable {read_ : SeedFields} {port : SiteEnd S T H → EndPort}

theorem address_inj (b : Point) (eq : address b i=address b j) : i=j := by
  have same : i.point=j.point := by
    unfold address atGuard at eq
    split at eq <;> split at eq <;> simp_all
  exact SiteEnd.column_injective (congrArg Prod.fst same)

theorem seed_walk (line : StationLine book nameAt port ss)
    (hops : (u::ss.records).IsChain (Adjacent g b))
    (at_ : ∀i∈u::ss.records, read_ (address b i)=(book (nameAt i)).map StationNode.seed)
    (cap : ss.records.length≤fuel) :
    walkSeeds g read_ (address b w) fuel (address b u) =
      walkTo book (nameAt w) fuel (nameAt u) := by
  induction line generalizing fuel with
  | point p z hold => cases fuel <;> simp [walkSeeds,walkTo]
  | @step p q r c rest x y left right next prev tail ih =>
    obtain ⟨last,final_⟩ := tail.last
    have width := c.width.trans_le rest.order
    have ne := left.ne final_ width
    have diff : address b p≠address b r := fun eq =>
      width.ne (congrArg (fun z : End => z.point.1) (address_inj _ eq))
    obtain ⟨first,links⟩ := List.isChain_cons_cons.mp hops
    have seed := at_ q (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [right.read_] at seed
    cases fuel with
    | zero => simp [Sites.records] at cap
    | succ fuel =>
      have later := ih links (fun i m => at_ i (List.mem_cons_of_mem _ m)) (fuel:=fuel)
        (by simpa [Sites.records] using cap)
      simp only [walkSeeds,walkTo,diff,ne,↓reduceIte,first.1,seed,Option.map_some,left.read_,
        next,right.read_,later]

end Spine
end DCH.Merger.ReversePatch
