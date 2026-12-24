module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginOld
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRemainder
import Mathlib.Tactic

/-! Matching old senders are cleared before writing either new archive.
The four low fields of every incident record carry only contact information. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing.Old.Coverage

variable {M : Layout} {book : Journal} {src stock : Bool → List SiteData} {x : Data}
  {h g : Heap} {v : Loc} {d : Bool} {j : Fin 10} {w : Word}
  (ok : Coverage book M x src stock)
  (pin : M.cut (M.index v) = false)
  (ed : CutUndo.Edits h g (Finish.Margin.touched book))

include ok pin

theorem low (lt : j.val < 6) :
    ¬ ∃ a, Finish.Margin.change book a (M.index v) j w := by
  rintro ⟨a,eq,field,_⟩
  change (entry book a).2.1 = .ptr (M.index v) at eq
  change j ∈ Finish.Margin.fields (entry book a).2.2 at field
  rcases ok.route a with no|⟨d,s,_,address_,tag⟩
  · rw [no] at eq
    contradiction
  rw [tag,Word.ptr.inj (address_.symm.trans eq),pin] at field
  simp [Finish.Margin.fields,TieBookWrapper.bit] at field
  rcases field with rfl|rfl|rfl|rfl <;> contradiction

theorem contacts (lt : j.val < 4) :
    ¬ Finish.Margin.touched book (M.index v) j w := by
  rintro (hits|⟨a,_,field,_⟩)
  · exact ok.low pin (by omega) hits
  change j ∈ ([4,5] : List (Fin 10)) at field
  simp at field
  rcases field with rfl|rfl <;> contradiction

theorem forget (mv : v ∈ x.all) {a} {s : SiteData} (mem : s ∈ src a) (at_ : WasAt s d v) :
    Finish.Margin.touched book (M.index v) (oi d) (.ptr s.addr) ↔ s ∉ stock a := by
  rw [← ok.erase a s mem d at_.1 v mv at_.2]
  constructor
  · rintro (hits|⟨i,e,_,k⟩)
    · exact (ok.low pin (by cases d <;> decide) hits).elim
    exact ⟨i,e,k.symm⟩
  rintro ⟨i,e,k⟩
  refine .inr ⟨i,e,?_,k.symm⟩
  change oi d ∈ ([4,5] : List (Fin 10))
  cases d <;> decide

include ed

theorem read_contact (lt : j.val < 4) {r} (lk : h.lookup (M.index v) = some r) :
    ∃ s, g.lookup (M.index v) = some s ∧ s j = r j := by
  obtain ⟨s,rd,set⟩ := ed.read _ _ lk
  exact ⟨s,rd,(set j).trans (ite_eq_right (ok.contacts pin lt))⟩

theorem purged (mv : v ∈ x.all) (sub : ∀ a, stock a ⊆ src a)
    (live : M.index v ∈ h) (n : ℕ)
    (old : Read h (M.index v) (oi d) (.ptr n) ↔
      ∃ a, ∃ z ∈ src a, WasAt z d v ∧ n = z.addr) :
    Read g (M.index v) (oi d) (.ptr n) ↔ ∃ a, ∃ z ∈ stock a, WasAt z d v ∧ n = z.addr := by
  obtain ⟨r,hr⟩ := Finmap.mem_iff.mp live
  obtain ⟨s,hs,set⟩ := ed.read _ _ hr
  constructor
  · rintro ⟨_,rd,ptr⟩
    cases Option.some.inj (hs.symm.trans rd)
    rw [set] at ptr
    split at ptr
    · contradiction
    rename_i no
    obtain ⟨a,z,m,hit,rfl⟩ := old.mp ⟨_,hr,ptr⟩
    rw [ptr,ok.forget pin mv m hit] at no
    exact ⟨a,z,not_not.mp no,hit,rfl⟩
  rintro ⟨a,z,m,hit,rfl⟩
  have gone := sub a m
  obtain ⟨_,read,ptr⟩ := old.mpr ⟨a,z,gone,hit,rfl⟩
  cases Option.some.inj (hr.symm.trans read)
  exact ⟨_,hs,by rw [set,ptr,ite_eq_right (mt (ok.forget pin mv gone hit).mp (not_not.mpr m))]⟩

end Indexing.Old.Coverage
end DCH.Unified.Merger.PhysMergerFinal.Finish
