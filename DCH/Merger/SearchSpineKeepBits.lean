module

public import DCH.Merger.SearchSpineSideBits
import Mathlib.Tactic

/-! The forward versus held classification agrees outside the
splice. The two saved wings are never traversed. -/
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

def kept (k : Cut) : Tape := k.front++k.back

theorem before_kept (k : Cut) : k.before.Perm (k.old++kept k) :=
  List.perm_append_comm_assoc ..

theorem after_kept (k : Cut) : k.after.Perm (k.fresh++kept k) :=
  List.perm_append_comm_assoc ..

theorem keystone (line : Line a b k.after) :
    (refs (k.fresh++kept k)).Nodup :=
  ((after_kept k).map ref).nodup_iff.mp line.sorted.unique

theorem ordered_split (cv : Cover ss rev xs) :
    (refs (ss.slots++held rev)).Nodup :=
  (cv.2.map ref).nodup_iff.mp cv.1.sorted.unique

theorem before_subset (k : Cut) : kept k⊆k.before :=
  fun _ m => (before_kept k).mem_iff.mpr (List.mem_append_right _ m)

theorem after_subset (k : Cut) : kept k⊆k.after :=
  fun _ m => (after_kept k).mem_iff.mpr (List.mem_append_right _ m)

theorem Window.excludes (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (prior : Opposite (K:=K) source hist.bands)
    (part : hist.Local i₀ j₀) (mx : x∈kept k) :
    x∉part.live.slots := by
  obtain ⟨l,r,front,mid,last,lo,hi⟩ := win.located
  have line := front.append (mid.append last)
  obtain ⟨_,md,_,_⟩ := part.cut_archive prior
  obtain ⟨_,cv⟩ := cover part.live md
  intro hit
  have ⟨a,b,c⟩ := cv.1.bounds (x:=x) (cv.2.mem_iff.mpr (List.mem_append_left _ hit))
  rcases List.mem_append.mp mx with m|m
  · exact b.not_ge (((front.bounds m).2.2.trans (lo.le line)).trans a)
  · exact b.not_ge ((c.trans (hi.le line)).trans (last.bounds m).1)

theorem Window.same_side (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (prior : Opposite (K:=K) source hist.bands)
    (after : Cover ss rev k.after) (patch : ArchivePatch part ss written)
    (image : k.fresh.Perm (patch.window.live.slots++zs)) (mx : x∈kept k) :
    x∈hist.slots ↔ x∈ss.slots := by
  have outside := win.excludes prior part mx
  have new : x∉patch.window.live.slots :=
    fun m => disjoint_refs (keystone after.1) (x:=x) (image.mem_iff.mpr (List.mem_append_left _ m)) mx rfl
  rw [congrArg Sites.slots part.same,Sites.slots_append,Sites.slots_append,(frame patch).2.2]
  simp only [List.mem_append,outside,new]

theorem side_mem (cv : Cover ss rev xs) (marked : Divides bits d ss.slots (held rev))
    (m : x∈xs) : bits (ref x)=d ↔ x∈ss.slots := by
  refine ⟨fun eq => ?_,fun hit => marked.1 _ hit⟩
  rcases List.mem_append.mp (cv.2.mem_iff.mp m) with active|held_
  · exact active
  · rw [marked.2 _ held_] at eq
    exact ((Bool.not_eq_self _).mp eq).elim

theorem fields_of_bits (cv : Cover ss rev xs)
    (at_ : ∀x∈xs,bits (ref x)=d ↔ x∈ss.slots) : Divides bits d ss.slots (held rev) := by
  refine ⟨fun x m => (at_ x (cv.2.mem_iff.mpr (List.mem_append_left _ m))).mpr m,?_⟩
  intro x m
  have wrong : bits (ref x)≠d := fun eq =>
    disjoint_refs (ordered_split cv) ((at_ x (cv.2.mem_iff.mpr (List.mem_append_right _ m))).mp eq) m rfl
  cases d <;> cases h : bits (ref x) <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,Bool.true_eq_false]

theorem stamp_fresh (k : Cut) (bits : SideBits) (d : Bool)
    (total : k.fresh.Perm (xs++ys)) (after : Line a b k.after) :
    let now := stamp d bits xs ys
    now.time=5*k.fresh.length+2 ∧ Divides now.ret d xs ys ∧
    ∀x∈kept k,now.ret (ref x)=bits (ref x) := by
  have nd := keystone after
  have sep := (List.nodup_append.mp (by simpa only [refs,List.map_append] using nd :
    (refs k.fresh++refs (kept k)).Nodup)).1
  have sorted : (refs (xs++ys)).Nodup := (total.map ref).nodup_iff.mp sep
  obtain ⟨cost,divides,other⟩ := stamped bits d xs ys sorted
  rw [total.length_eq,List.length_append]
  refine ⟨cost,divides,fun x m => other _ ?_⟩
  intro hit
  obtain ⟨y,mem,eq⟩ := List.mem_map.mp hit
  exact disjoint_refs nd (total.mem_iff.mpr mem) m eq

theorem Window.update_bits (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (patch : ArchivePatch part ss written) (before : Cover hist prior k.before)
    (after : Cover ss rev k.after) (initial : Divides bits d hist.slots (held prior))
    (image : k.fresh.Perm (patch.window.live.slots++zs)) (sub : zs⊆held rev) :
    Divides (stamp d bits patch.window.live.slots zs).ret d ss.slots (held rev) := by
  obtain ⟨_,labeled,other⟩ := stamp_fresh k bits d image after.1
  apply fields_of_bits after
  intro x mx
  rcases List.mem_append.mp ((after_kept k).mem_iff.mp mx) with fresh|retained
  · rcases List.mem_append.mp (image.mem_iff.mp fresh) with fwd|back
    · have m : x∈ss.slots := by
        rw [(frame patch).2.2]
        exact List.mem_append_right _ (List.mem_append_left _ fwd)
      exact iff_of_true (labeled.1 _ fwd) m
    · rw [labeled.2 _ back]
      exact iff_of_false (fun eq => (Bool.not_eq_self _).mp eq)
        (fun m => disjoint_refs (ordered_split after) m (sub back) rfl)
  · rw [other _ retained,side_mem before initial (before_subset k retained)]
    exact win.same_side prior after patch image retained

end Spine
end DCH.Merger.ReversePatch
