module

public import DCH.Hull.ChartEpochReload
public import DCH.Hull.ChartEpochTagged
import Mathlib.Tactic

/-! Assemble the fixed epoch calls from point edits and the scan and
initialization routine. Four private registers hold the replay cursor
and release head, disjoint from the editor and both clocks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : Stages S K}

theorem Seed.fixed (seed : Seed U A P) : Fixed U A P.assembled where
  initial := seed.initial
  size := by
    intro j a cr m big enough ready
    have local_ := (P.assembled_ready ..).mp ready
    exact (seed.size big enough local_).trans (P.assembled_room j)
  insert := by
    intro j a cr s own frame union dis ready p big room fresh arg
    let z : Buffer K := s
    have state : Ready A P a cr ⟨z.base.extra,own⟩ := (P.assembled_ready ..).mp ready
    obtain ⟨t,after,x,k,run,heap,apart,post,paid,_⟩ := seed.insert z.base union dis state
      p big room fresh arg
    have go := P.add.bank_runs z.extra run
    rw [Store.extend_base] at go
    refine ⟨t.extend z.extra,after,x,k,go.mono le_rfl (Nat.add_le_add_right (P.assembled_room j) _),
      heap,apart,?_,paid,trivial⟩
    rw [P.assembled_ready]
    change Ready A P _ _ ⟨(Store.base (K:=4) (t.extend z.extra)).extra,after⟩
    rw [Store.base_extend]
    exact post
  remove := by
    intro j a cr s own frame union dis ready n fit space p big live arg
    let z : Buffer K := s
    have state : Ready A P a cr ⟨z.base.extra,own⟩ := (P.assembled_ready ..).mp ready
    obtain ⟨t,after,x,k,run,heap,apart,post,paid,retire⟩ := seed.remove z.base union dis state
      n fit space p big live arg
    have go := P.erase.bank_runs z.extra run
    rw [Store.extend_base] at go
    refine ⟨t.extend z.extra,after,x,k,go.mono le_rfl (Nat.add_le_add_right (P.assembled_room j) _),
      heap,apart,?_,paid,?_⟩
    · rw [P.assembled_ready]
      change Ready A P _ _ ⟨(Store.base (K:=4) (t.extend z.extra)).extra,after⟩
      rw [Store.base_extend]
      exact post
    · intro low
      obtain ⟨⟨ps,points,nd,visited⟩,xs,spine,uniq,seen,head⟩ := retire low
      have ports (i : Fin 9) : (t.extend z.extra).reg (io i)=t.reg (port i) := by
        simp [io,Arena.port,Store.extend]
      exact ⟨⟨ps,(ports 5).symm ▸ points,nd,visited⟩,xs,spine,uniq,seen,(ports 6).trans head⟩
  rebuild := by
    intro j a cr s own frame union dis ready big enough
    exact seed.reload_runs s union dis ((P.assembled_ready ..).mp ready) big enough

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  (hs : Merger.Spec ops rep φ C)

def SeedEdits (hs : Merger.Spec ops rep φ C) (K : ℕ) :=
  { P : Stages (TaggedState hs) K // Seed (outer hs) (view hs) P }

def fromSeed (e : SeedEdits hs K) : OptimalEdits hs (K+4+2) :=
  fromFixed hs ⟨e.1.assembled,e.2.fixed⟩

def seedEditor (e : SeedEdits hs K) : Editor (optimal hs) (K+4+2+2) :=
  editor hs (fromSeed hs e)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
