module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueHeaders
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing
namespace WindowQueue

variable {x : Data} {r : ℕ} {h g k w q core : Heap} {z : SiteData} {p : Loc}
  {a tab : IncidentTable} {dead : Finset ℕ} {v y : Store R_win 10} {flip : Bool}

def Header (h : Heap) (z : SiteData) := ∃ l u, h.lookup z.addr = some (siteRow z l u)

theorem move_header (read : Header h z) (n : Option ℕ) (j : Fin 10) (value : Word)
    (field : j = 0 ∨ j = 1) : Header (updField h n j value) z := by
  obtain ⟨l,u,rd⟩ := read
  by_cases e : n = some z.addr
  · subst n
    rcases field with rfl|rfl
    · refine ⟨value,u,(updField_lookup_self _ _ rd).trans ?_⟩
      congr 1;funext i;fin_cases i <;> rfl
    refine ⟨l,value,(updField_lookup_self _ _ rd).trans ?_⟩
    congr 1;funext i;fin_cases i <;> rfl
  exact ⟨_,_,(updField_lookup_ne _ _ e).trans rd⟩

theorem trimmed {l u : Lists} (tr : Trail h l g u) (rd : Header h z) : Header g z := by
  induction tr with
  | start => exact rd
  | cut _ _ _ ih =>
    exact move_header (move_header ih _ _ _ (.inr rfl)) _ _ _ (.inl rfl)

structure Ready (g : Heap) (z : SiteData) : Prop where
  header : Header g z
  bounds : ∀ b ∈ [z.lo,z.hi], g.lookup b.addr = some (boundRow b)

theorem ready_rows (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (idx : ExteriorIndices x tab v k q) (det : Detached x r q w y) (mp : p ∈ x.all)
    (outside : ∀ i ∈ w, OutsideLane x i → (flip = true ∨ i ≠ (tab p).addr) →
      core.lookup i = w.lookup i)
    (m : z ∈ x.both) (gone : ∀ o, z.owner = some o → o.addr ∈ dead) :
    Ready core (unowned z) := by
  have keep {i : ℕ} {row : Row} (pos : i ∈ z.ids) (rd : w.lookup i = some row) :
      core.lookup i = some row := by
    have at_ := List.mem_flatMap.mpr (show ∃ u ∈ x.both, i ∈ u.ids from ⟨z,m,pos⟩)
    have off : OutsideLane x i := fun hit =>
      (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
        (List.mem_append_left _ hit) _ at_ rfl
    have ne : i ≠ (tab p).addr := by
      intro e
      have tag_ := tag_incident live log mp
      rw [← e,tag_site live log at_] at tag_
      contradiction
    exact (outside _ (Finmap.mem_of_lookup_eq_some rd) off (.inr ne)).trans rd
  constructor
  · obtain ⟨l,u,rd⟩ := unowned_row live log m gone
    have read : Header q (unowned z) := ⟨l,u,(idx.other _ (tag_site live log
      (List.mem_flatMap.mpr ⟨z,m,by simp [unowned,SiteData.ids]⟩))).trans rd⟩
    obtain ⟨w',tr,eq⟩ := det.log
    obtain ⟨l',u',lk⟩ := trimmed tr read
    have ne : z.addr ≠ r := by
      intro e
      apply root_out live.graph
      rw [both_eq,← e];exact List.mem_map_of_mem m
    refine ⟨l',u',keep (by simp [unowned,SiteData.ids]) ?_⟩
    rw [eq];exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  intro b mb
  change b ∈ [z.lo,z.hi] at mb
  obtain ⟨_,rd,tagged,_⟩ := bound_after live log m mb
  have pos : b.addr ∈ z.ids := by
    simp at mb;rcases mb with rfl|rfl <;> simp [SiteData.ids]
  have ne : b.addr ≠ r := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,e ▸ pos⟩))
  have off : b.addr ∉ both (archives x) := by
    rw [both_eq]
    intro hit
    obtain ⟨u,mu,e⟩ := List.mem_map.mp hit
    obtain ⟨_,_,old⟩ := (site_old live.graph mu).1
    have store : b.stored x h := by
      simp at mb
      obtain ⟨_,one,two⟩ := site_old live.graph m
      rcases mb with rfl|rfl <;> assumption
    rw [e,store.2.1] at old
    have eq := congrFun (Option.some.inj old) 6
    change Word.nil = Word.scalar _ at eq
    contradiction
  exact keep pos ((det.same _ ne off).trans ((idx.other _ tagged).trans rd))

end WindowQueue

end DCH.Unified.Merger.DisjointCoreWindow
