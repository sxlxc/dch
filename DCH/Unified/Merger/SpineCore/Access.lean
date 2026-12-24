module
public import DCH.Unified.Merger.SpineCore.Gap
public import DCH.Unified.Merger.DisjointCore.ViewGraph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {x : Data} {h g base : Heap} {root : ℕ} {tab : IncidentTable} {c : Columns}

def addresses (x : Data) := (spine x).map SiteData.addr

theorem in_archive (ov : SpineOverlay x g h) : spine x ⊆ x.both := by
  intro z m
  have n : z ∈ History.plain x z.polarity := by
    rw [←ov.streams];simp [m]
  have mem : z ∈ x.archive z.polarity := Data.mem_serial.mp (List.mem_filter.mp n).1
  cases e : z.polarity <;> rw [e] at mem
  · exact List.mem_append_left _ mem
  exact List.mem_append_right _ mem

theorem read_links (ov : SpineOverlay x g h) {l r : List ℕ} {i : ℕ}
    (eq : addresses x = l ++ i::r) :
    ∃ row, h.lookup i = some row ∧ row 7 = optPtr l.getLast? ∧ row 8 = front r := by
  obtain ⟨pre,t,cut,rfl,rem⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨z,post,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rem
  simpa [front] using ov.links pre z post cut

theorem read_line (ov : SpineOverlay x g h) : line h (addresses x) := by
  constructor
  · apply of_links
    intro l i r e
    obtain ⟨row,lk,_,q⟩ := read_links ov e
    exact ⟨row,lk,q⟩
  apply of_links
  intro l i r e
  have rev := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at rev
  obtain ⟨row,lk,p,_⟩ := read_links ov rev
  exact ⟨row,lk,by simpa only [List.getLast?_reverse,front] using p⟩

structure Ready (x : Data) (root : ℕ) (h : Heap) : Prop where
  header : h.lookup root = some (headerRow x)
  off : root ∉ both (archives x)
  chains : Chains h (archives x)
  walk : line h (addresses x)
  unique : (addresses x).Nodup
  sub : addresses x ⊆ both (archives x)

theorem viewPrepare (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (ord : Ordered x c) (hdr : h.lookup root = some (headerRow x)) : Ready x root h := by
  obtain ⟨q,canon,keep⟩ := live.origin
  have old := of_log canon .start
  refine ⟨hdr,root_out live.graph,⟨fun b => ?_,old.unique⟩,read_line ov,?_,?_⟩
  · have move {xs : List ℕ} {j : Fin 10} (p : Walk q j xs) (site : xs ⊆ both (archives x)) (lt : j.val < 6) : Walk h j xs := by
      apply p.move
      intro i m row lk
      have pos := site m
      rw [both_eq] at pos
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp pos
      have off : z.addr ∉ x.all.map Loc.addr := by
        intro addr
        have nd := live.graph.unique
        simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
        exact nd.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ addr)))
          _ (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩) rfl
      obtain ⟨q,rd,same⟩ := ov.read ((keep _ off).trans lk)
      exact ⟨q,rd,same j lt⟩
    have sub : archives x b ⊆ both (archives x) := by
      intro i m
      cases b
      · exact List.mem_append_left _ m
      exact List.mem_append_right _ m
    exact ⟨move (old.path b).1 sub (by decide),
      move (old.path b).2 (fun _ m => sub (List.mem_reverse.mp m)) (by decide)⟩
  · have un := old.unique
    rw [both_eq] at un
    apply List.pairwise_map.mpr
    apply ord.sorted.imp_of_mem
    intro a b ma mb le eq
    obtain rfl := List.inj_on_of_nodup_map un (in_archive ov ma) (in_archive ov mb) eq
    exact (ord.width a ma).not_ge le
  rw [both_eq]
  exact List.map_subset _ (in_archive ov)

theorem prepare (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (ord : Ordered x c) (hdr : h.lookup root = some (headerRow x)) : Ready x root h :=
  viewPrepare live.view ov ord hdr

end Extract

end DCH.Unified.Merger.SpineCore
