module

public import DCH.Parametric.LocalPhase

/-! Delete a line by its geometric coordinates. A dictionary read and
one owned-cell read furnish the actual address consumed by the update. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.LocalPhase
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ} {U : Set Point}

def hit (s : LocalPhase hs hp point tag U j) (p : Point) : TimeM ℕ (Option (Address × Cell (epochHeight j))) :=
  let v := LineMap.lookup s.index p
  let ans := v.ret.bind (fun i => (s.data.outer.epoch.head.directory.cells i).map (fun c => (i,c)))
  ⟨ans,v.time+2⟩

def LiveHit (s : LocalPhase hs hp point tag U j) (p : Point) (r : Address × Cell (epochHeight j)) :=
  s.data.outer.epoch.head.directory.cells r.1=some r.2 ∧ r.2.live=true ∧ r.2.line=p

theorem actual_hit (s : LocalPhase hs hp point tag U j) (p : Point) (present : p∈s.live) :
    ∃ r,(s.hit p).ret=some r ∧ s.LiveHit p r := by
  obtain ⟨i,m⟩ := (s.data.outer.visible p).mp present
  have found := (LineMap.lookup_ok s.index p).1.trans (s.names i p m)
  obtain ⟨c,m',alive,eq⟩ := Directory.live_of_read m
  refine ⟨(i,c),?_,m',alive,eq⟩
  change (LineMap.lookup s.index p).ret.bind _=_
  rw [found];simp only [Option.bind_some,m',Option.map_some]

def remove (s : LocalPhase hs hp point tag U j) (p : Point)
    (present : p∈s.live) (big : 256≤j) : TimeM ℕ (LocalPhase hs hp point tag U j) :=
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p present)
  let i := k.ret.1.1
  let c := k.ret.1.2
  let loc := k.ret.2.1
  let alive := k.ret.2.2.1
  let z := s.data.outer.erase i c loc alive big Rebuild.logBudget_mono
  let core := s.data.erase i c loc alive big Rebuild.logBudget_mono
  let read := s.data.outer.erase_read i c loc alive big Rebuild.logBudget_mono
  ⟨⟨core.ret,s.index,s.size.trans_eq z.count.symm,read.1.trans (s.numbered.trans z.count.symm),by
    intro r q m;change z.after.read r=some q at m;rw [read.2] at m
    split at m
    · contradiction
    · exact s.names _ _ m,
    by
      obtain ⟨ps,d,cs,t,prim,run,good⟩ := s.history
      exact ⟨_,_,_,_,_,.erase run i c loc alive big Rebuild.logBudget_mono,good⟩⟩,k.time+core.time+1⟩

theorem remove_ok (s : LocalPhase hs hp point tag U j) (gen : PairSeparated U) (mon : Monotone E) (p : Point)
    (present : p∈s.live) (big : 256≤j) :
    let z := s.remove p present big
    z.ret.count=s.count ∧ z.ret.live=s.live.erase p ∧
    z.time+z.ret.balance≤s.balance+Dynamic.fixedFactor hs hp*(E (j^4))^2+2*logBudget s.count+4 := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p present)
  let c := k.ret.1.2
  let i := k.ret.1.1
  let z := s.data.outer.erase i c k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  let v := s.data.erase i c k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  have eq : c.line=p := k.ret.2.2.2
  have bound := (Dynamic.reserve_erase gen mon s.data (s.funded gen big mon) i c k.ret.2.1 k.ret.2.2.1 big).2
  have search := (LineMap.lookup_ok s.index p).2
  have lg : 2*logBudget s.index.size≤2*logBudget s.count := Nat.mul_le_mul_left 2 (Rebuild.logBudget_mono s.size)
  refine ⟨z.count,z.geometry.trans (congrArg (Finset.erase s.live) eq),?_⟩
  change (LineMap.lookup s.index p).time+2+v.time+1+Dynamic.reserve U v.ret≤Dynamic.reserve U s.data+Dynamic.fixedFactor hs hp*(E (j^4))^2+2*logBudget s.count+4
  change v.time+Dynamic.reserve U v.ret≤_ at bound
  omega

end DCH.Parametric.Outer.Catalog.LocalPhase
