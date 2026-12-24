module

public import DCH.Unified.Merger.MergerBands.Anchors
public import DCH.Unified.Merger.MergerBands.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Update
open SymbolicApply

structure Cache where
  left : Candidate
  center : Candidate
  right : Candidate
  roof : List ℕ
  header : Option ℕ

def Cache.edit (c : Cache) (xs : List Patch.Entry) : Edit :=
  ⟨xs,c.left,c.center,c.right,c.roof,c.header⟩

structure Cache.Stored (c : Cache) (pool : Finset Point) (s : Store ApplyRegs 10) (n : ℕ) : Prop where
  points : ∀ x ∈ c.left.toList ++ c.center.toList ++ c.right.toList,
    x.2.a ∈ activePool pool ∧ x.2.b ∈ activePool pool
  old : s.reg applyOldRoofReg = Arena.front c.roof .nil
  hdr : match c.header with
    | none => s.reg applyRoofHdrReg = .nil
    | some i => s.reg applyRoofHdrReg = .ptr i ∧ i ∈ s.heap ∧ i ∉ c.roof ∧
        ∀ a k, c.center = some (a,k) → i ≠ a
  left : CandStored s.heap (s.reg (applyMarkEmbed cand0Reg)) c.left
  mid : CandStored s.heap (s.reg (applyMarkEmbed cand1Reg)) c.center
  right : CandStored s.heap (s.reg (applyMarkEmbed cand2Reg)) c.right
  unique : c.roof.Nodup
  owns : SymbolicClip.OwnershipRows s.heap c.roof
  outside : ∀ a k, c.center = some (a,k) → a ∉ c.roof
  bound : c.roof.length ≤ 3*(n+1)

private theorem liftCand {f h : Rows 10} {w : Word} {c : Candidate} (inc : Seed.Contains f h)
    (a : CandStored f w c) : CandStored h w c := by
  rcases c with _|⟨i,k⟩
  · exact a
  obtain ⟨ptr,p,q,r,l,u,lk,left,right,prev,next,⟨x,m,z⟩,⟨y,n,v⟩⟩ := a
  exact ⟨ptr,p,q,r,l,u,inc _ _ lk,left,right,prev,next,⟨x,inc _ _ m,z⟩,⟨y,inc _ _ n,v⟩⟩

private theorem liftSpine {f h : Rows 10} {xs : List ℕ} (inc : Seed.Contains f h)
    (a : SymbolicClip.OwnershipRows f xs) :
    SymbolicClip.OwnershipRows h xs ∧ ∀ i ∈ xs, i ∈ f := by
  induction xs with
  | nil => exact ⟨trivial,by simp⟩
  | cons j xs ih =>
    obtain ⟨⟨r,l,z⟩,tail⟩ := a
    obtain ⟨rest,mem⟩ := ih tail
    refine ⟨⟨⟨r,inc _ _ l,z⟩,rest⟩,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.mem_iff.mpr ⟨_,l⟩
    exact mem _ m

theorem Cache.Stored.ready {c : Cache} {pool : Finset Point} {s : Store ApplyRegs 10}
    {xs : List Patch.Entry} {g h : Rows 10} {w : Word}
    (a : c.Stored pool s xs.length) (pts : ∀ x ∈ xs, x.2 ∈ activePool pool)
    (chain : Patch.Chain g w xs) (heap : h = g ∪ s.heap) (sep : g.Disjoint s.heap) :
    (c.edit xs).Ready pool ((⟨s.reg,h⟩ : Store ApplyRegs 10).put applyPatchHeadReg w) := by
  have new : Seed.Contains g h := by
    intro i r lk
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have inc : Seed.Contains s.heap h := by rw [heap];exact fun _ _ => under sep
  have away (i) (m : i ∈ s.heap) : i ∉ xs.map Prod.fst := by
    rw [← List.mem_toFinset,← chain.keys]
    exact fun z => sep i z m
  have other (j) : applyMarkEmbed j ≠ applyPatchHeadReg := by
    intro eq
    have ne := congrArg Fin.val eq
    change j.val = MarkRegs + 0 at ne
    omega
  have old : applyOldRoofReg ≠ applyPatchHeadReg := by
    intro eq
    have ne := congrArg Fin.val eq
    change MarkRegs+1 = MarkRegs+0 at ne
    omega
  have hdr : applyRoofHdrReg ≠ applyPatchHeadReg := by
    intro eq
    have ne := congrArg Fin.val eq
    change MarkRegs+2 = MarkRegs+0 at ne
    omega
  obtain ⟨ptr,rows⟩ := chain.stored new
  obtain ⟨spine,mem⟩ := liftSpine inc a.owns
  refine ⟨pts,a.points,by simp [Store.put,Cache.edit,ptr],?_,?_,?_,?_,?_,by rw [ptr] at rows;exact rows,
    a.unique,spine,fun i m => away i (mem i m),?_,a.outside,a.bound⟩
  · simpa only [Store.put,Function.update_of_ne old,Cache.edit] using a.old
  · have ok := a.hdr
    cases e : c.header with
    | none => simp only [e] at ok; simpa only [Store.put,Function.update_of_ne hdr,Cache.edit,e] using ok
    | some i =>
      simp only [e] at ok
      obtain ⟨reg,m,ne,diff⟩ := ok
      simp only [Store.put,Function.update_of_ne hdr,Cache.edit,e]
      exact ⟨reg,heap ▸ Finmap.mem_union.mpr (.inr m),ne,away i m,diff⟩
  · simpa only [Store.put,Function.update_of_ne (other _),Cache.edit] using liftCand inc a.left
  · simpa only [Store.put,Function.update_of_ne (other _),Cache.edit] using liftCand inc a.mid
  · simpa only [Store.put,Function.update_of_ne (other _),Cache.edit] using liftCand inc a.right
  intro i k eq
  have mid := a.mid
  change c.center = _ at eq
  rw [eq] at mid
  obtain ⟨_,_,_,r,_,_,lk,_⟩ := mid
  exact away i (Finmap.mem_iff.mpr ⟨r,lk⟩)

end Update
end DCH.Unified.Merger.MergerBands
