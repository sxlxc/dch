module

public import DCH.Parametric.SymbolicEmit
public import DCH.Parametric.EpochReserve

/-! A genuine execution of the original primary and the symbolic
interval tree. The ordinary unperturbed secondary state is a proof
index. Only the symbolic resident state is used for measured operations. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

abbrev ExecSymbolic (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :=
  Sentinels.Symbolic.run hp point (Sentinels.Symbolic.powers tag) tag j

theorem symbolic_append (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Sentinels.Symbolic.Mutable V) (cs ds : List SCall) :
    let a := ExecSymbolic hp point tag j s cs
    let b := ExecSymbolic hp point tag j a.ret.data ds
    let c := ExecSymbolic hp point tag j s (cs++ds)
    c.ret.data=b.ret.data ∧ c.time=a.time+b.time := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,(Nat.zero_add _).symm⟩
  | cons a cs ih =>
    let z := a.exec hp point (Sentinels.Symbolic.powers tag) tag j s
    have step := ih z.ret.data
    refine ⟨step.1,?_⟩
    change z.time+(ExecSymbolic hp point tag j z.ret.data (cs++ds)).time=_
    rw [step.2,←Nat.add_assoc];rfl

def Added.execute {σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Sentinels.Symbolic.Mutable V) (z : Added (σ:=σ) rep dep) : TimeM ℕ (Sentinels.Symbolic.Mutable V) :=
  let journal := z.emit tag
  let ran := ExecSymbolic hp point tag j s journal.ret
  ⟨ran.ret.data,journal.time+ran.time+1⟩

def Removed.execute {σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Sentinels.Symbolic.Mutable V) (z : Removed (σ:=σ) rep dep) : TimeM ℕ (Sentinels.Symbolic.Mutable V) :=
  let journal := z.emit tag
  let ran := ExecSymbolic hp point tag j s journal.ret
  ⟨ran.ret.data,journal.time+ran.time+1⟩

/-- The indices record, respectively, original real state, symbolic
resident state, inserted points, deletions, symbolic/real receipts,
actual work, ghost unperturbed work, and physical primary work. -/
inductive SymbolicTrace :
    Dynamic hs A hp point tag j → Sentinels.Symbolic.Mutable V → List Point → ℕ →
    List SCall → List SecondaryCall → ℕ → ℕ → ℕ → Prop where
  | start (base : ℕ) : SymbolicTrace (Dynamic.empty hs A hp point tag j base) (Sentinels.Symbolic.empty hp) [] 0 [] [] 0 0 0
  | add {s idx ps d sc cs w elapsed prim} (prior : SymbolicTrace s idx ps d sc cs w elapsed prim) (p : Point)
      (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p∉s.outer.epoch.lines) (ticket : point (tag p)=p) :
      SymbolicTrace (s.insert p big room fresh ticket).ret ((s.outer.add p big room fresh).data.execute hp point tag j idx).ret (ps++[p]) d
        (sc++(s.outer.add p big room fresh).data.symbolic tag) (cs++(s.outer.add p big room fresh).data.calls tag) (w+((s.outer.store.add hs (degree j) (rankBudget j) p).time+((s.outer.add p big room fresh).data.execute hp point tag j idx).time)) (elapsed+(s.insert p big room fresh ticket).time) (prim+(s.outer.store.add hs (degree j) (rankBudget j) p).time)
  | erase {s idx ps d sc cs w elapsed prim} (prior : SymbolicTrace s idx ps d sc cs w elapsed prim)
      (i : Address) (c : Cell (epochHeight j)) (loc : s.outer.epoch.head.directory.cells i=some c)
      (live : c.live=true) (big : 256≤j) (mon : Monotone D) :
      SymbolicTrace (s.erase i c loc live big mon).ret ((s.outer.erase i c loc live big mon).data.execute hp point tag j idx).ret ps (d+1)
        (sc++(s.outer.erase i c loc live big mon).data.symbolic tag) (cs++(s.outer.erase i c loc live big mon).data.calls tag) (w+((s.outer.store.remove hs (rankBudget j) s.outer.epoch.valid.2.2 i).time+((s.outer.erase i c loc live big mon).data.execute hp point tag j idx).time)) (elapsed+(s.erase i c loc live big mon).time) (prim+(s.outer.store.remove hs (rankBudget j) s.outer.epoch.valid.2.2 i).time)

namespace SymbolicTrace
variable {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}

theorem plain (r : SymbolicTrace s idx ps d sc cs w elapsed prim) : Dynamic.CostTrace s ps d cs elapsed prim := by
  induction r with
  | start => exact .start _
  | add _ p big room fresh tk ih => exact .add ih p big room fresh tk
  | erase _ i c look alive big mon ih => exact .erase ih i c look alive big mon

theorem source_mono {a : SCall} {S T : Finset Point} (r : a.From S) (sub : S⊆T) : a.From T := by
  intro t m;obtain ⟨B,b,rest⟩ := r t m;exact ⟨B,b.trans sub,rest⟩

theorem source (r : SymbolicTrace s idx ps d sc cs w elapsed prim) : ∀ a∈sc,a.From ps.toFinset := by
  induction r with
  | start => simp
  | @add s idx ps d sc cs w elapsed prim prev p big room fresh tk ih =>
    have sub (q) (m : q∈ps.toFinset) : q∈(ps++[p]).toFinset := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp m))
    intro a m;rcases List.mem_append.mp m with old|new_
    · exact source_mono (ih a old) sub
    · apply source_mono (s.outer.add_source p big room fresh tag a new_)
      intro q m;rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · exact sub _ (prev.plain.live m)
  | @erase s idx ps d sc cs w elapsed prim prev i c loc alive big mon ih =>
    intro a m;rcases List.mem_append.mp m with old|new_
    · exact ih a old
    · exact source_mono (s.outer.erase_source i c loc alive big mon tag a new_) prev.plain.live

theorem index (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    (ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).ret.data=idx := by
  induction r with
  | start => rfl
  | @add s idx ps d sc cs w elapsed prim prev p big room fresh tk ih =>
    let z := s.outer.add p big room fresh
    rw [(symbolic_append hp point tag j _ sc (z.data.symbolic tag)).1,ih]
    change _=(ExecSymbolic hp point tag j idx (z.data.emit tag).ret).ret.data
    rw [(z.data.emit_ok tag).1]
  | @erase s idx ps d sc cs w elapsed prim prev i c loc alive big mon ih =>
    let z := s.outer.erase i c loc alive big mon
    rw [(symbolic_append hp point tag j _ sc (z.data.symbolic tag)).1,ih]
    change _=(ExecSymbolic hp point tag j idx (z.data.emit tag).ret).ret.data
    rw [(z.data.emit_ok tag).1]

end SymbolicTrace
end DCH.Parametric.Outer.Catalog
