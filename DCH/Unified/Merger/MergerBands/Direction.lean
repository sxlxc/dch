module

public import DCH.Unified.Merger.MergerBands.Records
public import DCH.Unified.Merger.MergerBands.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate Seeding PerturbBridge

theorem Patch.Chain.cursor {g h : Rows 10} {xs : List Patch.Entry} {w : Word}
    (a : Patch.Chain g w xs) (inc : Seed.Contains g h) :
    Renew.Cursor h w (xs.map Prod.snd) := by
  refine ⟨xs,a.path.mono ?_,?_,rfl⟩
  · intro i m
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.path.mem_keys _ m))
    exact (inc _ _ l).trans l.symm
  intro x m
  obtain ⟨r,l,z⟩ := a.points x m
  exact ⟨r,inc _ _ l,z⟩

theorem Sources.cursors {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned h : Rows 10} (src : Sources d root I loc owned) (inc : Seed.Contains owned h) :
    ∃ header, h.lookup root = some header ∧
      Renew.Cursor h (header 1) (east I) ∧ Renew.Cursor h (header 2) (west I) := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,_,left,right,wx,ey,dis,_,fresh,rfl⟩ := src.parts
  have both : Seed.Contains (r ∪ l) h := by
    intro i v lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have n : i ≠ root := fun e => fresh (e ▸ Finmap.mem_union.mpr (.inl m))
    apply inc
    rw [Finmap.lookup_insert_of_ne _ n,Finmap.lookup_union_left m,lk]
  refine ⟨_,inc _ _ (Finmap.lookup_insert _),?_,?_⟩
  · rw [← ey,show directoryRow (.ptr dir) y x 1 = y by simp [directoryRow]]
    exact right.cursor fun i v lk => both i v
      ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)
  rw [← wx,show directoryRow (.ptr dir) y x 2 = x by simp [directoryRow]]
  exact left.cursor fun i v lk => both i v (under dis lk)

namespace Init
open Renew

def Certifies (V : List TaggedPoint) (bs : List Gaps.Band) (t : Params) : Prop :=
  ∀ {A B : List Point} (legal : (Inputs.mk A B).Legal) (b : Directional A B legal.1),
    GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point) →
    Disjoint A.toFinset B.toFinset → b.Runs → b.Correct →
    (∀ g ∈ bs.flatMap Gaps.Band.gaps, g.denominatorsNeZero t) →
    List.Forall₂ (Gaps.Band.Matches t b.out.selections) bs b.out.bands →
    V.map (·.eval t) = B →
    let w := initial V (bs.flatMap Gaps.Band.gaps)
    List.Forall₂ (fun (c : SymShortcut) (k : Shortcut) =>
      k.left = c.left.eval t ∧ k.right = c.right.eval t) w.result.2 b.out.cuts ∧
    symCreateFamily t w.result = b.out.cuts.toFinset ∧
    ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
      gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
      gs.length ≤ 4*(1+A.length+B.length) ∧
      InitialFamily A.toFinset B.toFinset gs b.out.cuts

theorem certifies {V : List TaggedPoint} {bs : List Gaps.Band} {pool : Finset Point}
    (pts : ∀ x ∈ V, x ∈ activePool pool)
    (cols : ∀ g ∈ bs.flatMap Gaps.Band.gaps, ∀ x ∈ g.points, x ∈ activePool pool) :
    ∀ᶠ t in levels, Certifies V bs t := by
  have good : (initial V (bs.flatMap Gaps.Band.gaps)).InPool pool :=
    ⟨by simp [initial],by simp [initial],pts,cols⟩
  filter_upwards [initial_sound good] with t sound
  intro A B legal b gp dis run correct den ok order
  exact sound legal b gp dis run correct den
    (Gaps.eval_initial legal gp dis run correct ok) order

/-- Only the vertex and band heads are inputs. Both empty scan lists
are initialized by machine instructions. -/
def direction : Routine Regs 10 :=
  .seq 0 (rClear (Banks.right 16 _ (Fin.castAdd (16+CreateRegs) 0)))
    (.seq 0 (rClear (Banks.right 16 _ (Banks.right 16 _ (port cInGuards)))) localRoutine)

theorem direction_runs {v m b : Port} {d : Fin CreateRegs → Word} {h : Rows 10}
    {V : List TaggedPoint} {bs : List Gaps.Band} {pool : Finset Point}
    (src : Cursor h (v 0) V) (rows : Gaps.Records h (b 0) bs)
    (pts : ∀ x ∈ V, x ∈ activePool pool)
    (cols : ∀ g ∈ bs.flatMap Gaps.Band.gaps, ∀ x ∈ g.points, x ∈ activePool pool) :
    let w := initial V (bs.flatMap Gaps.Band.gaps)
    ∃ (v' m' u : Mem) (t : Machine) (k : Rows 10),
      direction.Runs (args v m b d h) (args v'.reg m'.reg u.reg t.reg t.heap)
        ((w.size+1)*localRate+4) (h.keys.card+4*w.size) ∧ Installed t w h ∅ k ∧
      (∀ᶠ t in levels, Certifies V bs t) := by
  let w := initial V (bs.flatMap Gaps.Band.gaps)
  let m' := Function.update m 0 Word.nil
  let d' := Function.update d cInGuards Word.nil
  have nil : d' cInGuards = .nil := Function.update_self ..
  have ready : Local v m' b d' h w h := by
    refine ⟨⟨∅,[],by simp,fun _ m _ => Finmap.notMem_empty m,by simp,by simp,rfl,
      nil,nil,trivial⟩,⟨[],?_,by simp,rfl⟩,src,rows.sweep⟩
    exact Function.update_self ..
  obtain ⟨x,y,u,t,a,k,run,out⟩ := localRoutine_runs ready
  have zero : a.keys.card ≤ 0 := by obtain ⟨_,_,_,_,le,_⟩ := out.guards;exact le
  have emp : a = ∅ := by
    apply Finmap.ext_lookup
    intro i
    rw [Finmap.lookup_empty]
    apply Finmap.lookup_eq_none.mpr
    intro m
    exact (Nat.not_lt_of_ge zero) (Finset.card_pos.mpr ⟨i,m⟩)
  subst a
  let i := Banks.right 16 (16+(16+CreateRegs)) (Fin.castAdd (16+CreateRegs) 0)
  let j := Banks.right 16 (16+(16+CreateRegs)) (Banks.right 16 _ (port cInGuards))
  have first : (args v m b d h).put i .nil = args v m' b d h := by
    unfold args i
    rw [Banks.put_right]
    congr 1
    funext z
    refine Fin.addCases (fun l => ?_) (fun r => ?_) z
    · by_cases e : l = 0
      · subst l; simp [m']
      simp [m',e,show Fin.castAdd (16+CreateRegs) l ≠ Fin.castAdd (16+CreateRegs) 0 from
        fun eq => e (Fin.ext (congrArg (Fin.val (n:=16+(16+CreateRegs))) eq))]
    have ne : Fin.natAdd 16 r ≠ Fin.castAdd (16+CreateRegs) (0 : Fin 16) := by
      intro e
      have he := congrArg Fin.val e
      change 16+r.val = 0 at he
      omega
    rw [Function.update_of_ne ne]
    exact (Banks.right_reg ..).trans (Banks.right_reg ..).symm
  have second : (args v m' b d h).put j .nil = args v m' b d' h := by
    unfold args j
    rw [Banks.put_right]
    have inner := congrArg Store.reg (Banks.put_right b d h cInGuards .nil)
    have mid := congrArg Store.reg
      (Banks.put_right m' (Banks.store b d h).reg h (port cInGuards) .nil)
    change Function.update (Banks.store b d h).reg (port cInGuards) .nil =
      (Banks.store b d' h).reg at inner
    rw [inner] at mid
    exact congrArg (fun f => Banks.store v f h) mid
  have go := rClear_runs (args v m b d h) i
  have next := rClear_runs (args v m' b d h) j
  rw [first] at go
  rw [second] at next
  refine ⟨x,y,u,t,k,(Routine.seq_runs 0 go (Routine.seq_runs 0 next run)).mono
    (by unfold w; omega) ?_,out,certifies pts cols⟩
  exact max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl)

end Init
end DCH.Unified.Merger.MergerBands
