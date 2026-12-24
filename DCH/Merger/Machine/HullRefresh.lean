module

public import DCH.Merger.Machine.FlagGeometry
import Mathlib.Tactic

/-! Follow both current source headers from the persistent directory,
then compute the geometric hull on their actual linked occurrence
rows, including coincident coordinates and endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.HullRefresh
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def fetchSources (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.read 9 3 0,.read 0 1 0,.read 9 4 1,.read 1 1 1,.clear 2,.clear 3],.go 1⟩ else ⟨[],.stop⟩

abbrev beginScan := Link.left (Fintype.card (Pos ScanMachine.blocks)) (entry MergeMachine.blocks 0)
abbrev phase1 := Link.thenCode (instruction fetchSources) UnionScan.text_ beginScan
abbrev phase2 := Link.thenCode phase1 (instruction ReverseMachine.blocks) (entry ReverseMachine.blocks 0)
abbrev text_ := Link.thenCode phase2 (instruction VisibleFlags.blocks) (entry VisibleFlags.blocks 0)
abbrev len {n : ℕ} (_ : Link.Bytecode n) := n
abbrev start := Link.left (len (instruction VisibleFlags.blocks)) (Link.left (len (instruction ReverseMachine.blocks))
  (Link.left (len UnionScan.text_) (entry fetchSources 0)))
abbrev program := standard text_ start

structure Roots (m : Memory) (dir left right : ℕ) (A B : List Cell) : Prop where
  current : m.regs 9=.ptr dir
  leftHeader : FingerTree.Code.read m.heap dir 3=some (.ptr left)
  rightHeader : FingerTree.Code.read m.heap dir 4=some (.ptr right)
  leftSource : Thread m.heap left A
  rightSource : Thread m.heap right B

theorem fetch_ (m : Memory) (dir left right : ℕ) (A B : List Cell) (roots : Roots m dir left right A B) :
    ∃ n : Memory, Trace (machine fetchSources) (state fetchSources (entry fetchSources 0) m) (state fetchSources (entry fetchSources 1) n)
      7 m.heap.keys.card ∧ n.heap=m.heap ∧ n.regs 0=head A ∧ n.regs 1=head B ∧ n.regs 2=.nil ∧ n.regs 3=.nil := by
  obtain ⟨directory,ld,a⟩ := fetch roots.leftHeader
  have b : directory 4=.ptr right := by simpa [FingerTree.Code.read,ld] using roots.rightHeader
  obtain ⟨l,ll,first⟩ := fetch roots.leftSource.forward.1
  obtain ⟨u,ul,second⟩ := fetch roots.rightSource.forward.1
  have hd (xs : List Cell) : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  rw [hd] at first second
  let n := ((((m.set 0 (head A)).set 1 (head B)).set 2 .nil).set 3 .nil)
  have run := block fetchSources (b:=0) (dst:=1) (m:=m) (n:=n)
    (by simp [fetchSources,runOps,Op.apply,n,Memory.set,roots.current,ld,a,b,ll,first,ul,second,Function.update,Function.update_idem]) rfl
  exact ⟨n,by simpa [fetchSources,Op.allocations] using run,rfl,by simp [n,Memory.set,Function.update],
    by simp [n,Memory.set,Function.update],by simp [n,Memory.set,Function.update],by simp [n,Memory.set]⟩

structure StableRows (h : Storage) (dir : ℕ) (old : List Point) (loc : Point → ℕ) (source : List Cell) : Prop where
  rows : VisibleFlags.Valid h dir (source.map (VisibleFlags.row old loc))
  separate : (source.map (fun q => loc q.point)).Disjoint (source.map Cell.addr)
  injective : ∀ q∈source, ∀ x∈source, loc q.point=loc x.point → q.point=x.point

theorem prepareRows {h k : Storage} {dir old loc} {source out : List Cell} (stable : StableRows h dir old loc source)
    (part : out⊆source) (points : (out.map Cell.point).Nodup)
    (preserved : ∀ i f, (f=2 ∨ f=8) → FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    let rs := (out.map (VisibleFlags.row old loc)).reverse
    VisibleFlags.Valid k dir rs ∧ (rs.map VisibleFlags.Row.handle).Nodup ∧
    (rs.map VisibleFlags.Row.handle).Disjoint (rs.map VisibleFlags.Row.shell) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    have rec_ := stable.rows _ (List.mem_map_of_mem (f:=VisibleFlags.row old loc) (part hq))
    rcases rec_ with ⟨a,b,c⟩
    exact ⟨(preserved _ 2 (by decide)).trans a,(preserved _ 8 (by decide)).trans b,(preserved _ 2 (by decide)).trans c⟩
  · rw [List.map_reverse,List.nodup_reverse,List.map_map]
    change (out.map (fun q => loc q.point)).Pairwise (·≠·)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp points)
    intro x y hx hy different eq
    exact different (stable.injective _ (part hx) _ (part hy) eq)
  · intro i a b
    simp only [List.map_reverse,List.mem_reverse,List.map_map,List.mem_map] at a b
    obtain ⟨x,hx,eq⟩ := a
    obtain ⟨y,hy,co⟩ := b
    exact stable.separate (List.mem_map.mpr ⟨x,part hx,eq⟩) (List.mem_map.mpr ⟨y,part hy,co⟩)

end DCH.Merger.Physical.HullRefresh
