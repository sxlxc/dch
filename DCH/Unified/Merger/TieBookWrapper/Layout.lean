module
public import DCH.Unified.Merger.TieBookWrapper.Closed
public import DCH.Unified.Merger.TieBookWrapper.Report
public import DCH.Unified.JoinDelete.Routines
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {M : DisjointPaddedMerger} {d : Directory} {dir k r : ℕ} {I : Inputs}
  {s : Mem} {a h c b f o : Heap} {m u : Name} {w : Word} {H : Finset Point} {xs : List Point}

structure Output (M : DisjointPaddedMerger) (d : Directory) (dir : ℕ) (I : Inputs)
    (k : ℕ) (s : Mem) (f : Heap) (m : Name) (xs : List Point) : Prop where
  top : s.reg 9 = .ptr dir
  rows : ∃ h o loc ids, s.heap = h ∪ o ∪ f ∧ h.Disjoint f ∧ o.Disjoint f ∧ h.Disjoint o ∧
    o.keys = ids.toFinset ∧ ids.Nodup ∧ Rep M d dir I loc k h ∧ loc.locate = m ∧
    ReportPacket10 d s.heap loc (s.reg 0) xs ids

theorem Published.layout {v : Data} {S : Set Point} (y : Published v d s (c ∪ f) S m xs)
    (cf : c.Disjoint f) :
    ∃ b o, Split s.heap (c ∪ b ∪ o) f ∧ c.Disjoint b ∧ (c ∪ b).Disjoint o ∧
      Book v S m b (s.reg 5) ∧ Public d m o (s.reg 0) xs := by
  obtain ⟨b,o,x,ofr,bk,out⟩ := y.rows
  obtain ⟨z,bf,ofr'⟩ := x.rotate ofr cf
  obtain ⟨cb,co,cf'⟩ := (show c.Disjoint b ∧ c.Disjoint o ∧ c.Disjoint f by
    simpa only [rows_disjoint_union_right] using z.sep)
  obtain ⟨bo,bf'⟩ := rows_disjoint_union_right.mp bf
  refine ⟨b,o,⟨by rw [z.eq,Finmap.union_assoc,Finmap.union_assoc],?_⟩,cb,
    rows_disjoint_union_left.mpr ⟨co,bo⟩,bk,out⟩
  exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨cf',bf'⟩,ofr'⟩

theorem assemble (legal : I.Legal) (flags : Tie.Flags I H) (core : M.CoreRep d r I H u k c)
    (stored : DirStored10 d f I.points) (cb : c.Disjoint b) (bo : (c ∪ b).Disjoint o)
    (df : (c ∪ b ∪ o).Disjoint f) (fresh : dir ∉ c ∪ b ∪ o ∪ f)
    (bk : Book (values d I H u) (Tie.Book.scope I) m b w)
    (out : Public d m o (s.reg 0) xs)
    (heap : s.heap = (c ∪ b ∪ o ∪ f).insert dir (header r w)) (top : s.reg 9 = .ptr dir) :
    Output M d dir I k s f m xs := by
  let owned := (c ∪ b).insert dir (header r w)
  obtain ⟨cf,ofr⟩ := rows_disjoint_union_left.mp df
  simp only [Finmap.mem_union,not_or] at fresh
  have dis : owned.Disjoint f := rows_disjoint_insert_left cf fresh.2
  have sep : owned.Disjoint o := rows_disjoint_insert_left bo fresh.1.2
  have eq : s.heap = owned ∪ o ∪ f := by rw [heap,Finmap.insert_union,Finmap.insert_union]
  obtain ⟨ids,key,n,pkt⟩ := out.rows
  refine ⟨top,owned,o,table m (Tie.Book.scope I),ids,eq,dis,ofr,sep,key,n,
    ⟨legal,⟨r,H,u,c,b,w,flags,core,bk,cb,by simpa only [Finmap.mem_union,not_or] using fresh.1.1,rfl⟩,
      ?_,bk.valid stored.2⟩,rfl,transport pkt (fun _ _ => rfl) ?_⟩
  · intro p mp mb
    obtain ⟨_,lk,_⟩ := stored.1 p mp
    exact dis _ mb (Finmap.mem_of_lookup_eq_some lk)
  intro i row l
  rw [eq]; exact leftRead (rightRead sep l)

theorem unmount {row : Row} (x : Split h (a.insert dir row) f) (n : dir ∉ a) :
    Split h a (f.insert dir row) ∧ dir ∉ f := by
  have nf : dir ∉ f := x.sep _ (Finmap.mem_insert.mpr (.inl rfl))
  refine ⟨⟨by rw [x.eq,← Finmap.insert_union,rows_insert_union_right n],?_⟩,nf⟩
  intro j m mj
  rcases Finmap.mem_insert.mp mj with rfl|q
  · exact n m
  exact x.sep _ (Finmap.mem_insert.mpr (.inr m)) q

theorem mount {row : Row} (x : Split h a (f.insert dir row)) (n : dir ∉ f) :
    h = (a ∪ f).insert dir row ∧ a.Disjoint f ∧ dir ∉ a ∪ f := by
  have na : dir ∉ a := fun m => x.sep _ m (Finmap.mem_insert.mpr (.inl rfl))
  exact ⟨by rw [x.eq,rows_insert_union_right na],fun i mi mf =>
    x.sep i mi (Finmap.mem_insert.mpr (.inr mf)),by simp [na,n]⟩

end DCH.Unified.Merger.TieBookWrapper
