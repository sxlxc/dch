module

public import DCH.Merger.Machine.BridgeRayRetirementPass

/-! Build the two retired-event lists. The program extends the finite
difference queue in place and uses the second head for reversed ray pairs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

abbrev RetiredEntry := ℕ × Tagged

def prependLost (J : Inputs) (old : Ray→Option RayRow) (i : Ray)
    (xs : Bool→List RetiredEntry) (dir : Bool) :=
  if dir=i.2 then lostEntries J old i ++ xs dir else xs dir

def retiredLists (J : Inputs) (old : Ray→Option RayRow) (base : Bool→List RetiredEntry) :
    List Ray → Bool → List RetiredEntry
  | [] => base
  | i::is => prependLost J old i (retiredLists J old base is)

def retiredSlots : List Ray → Code
  | [] => .skip
  | i::is => .seq (retiredSlots is) (retireSlot i)

def residentLists (s : Mem) (xs : Bool→List RetiredEntry) :=
  ∀g,s.reg (retirePort g)=nextAt ((xs g).map Prod.fst) .nil ∧ Links s.heap 4 ((xs g).map Prod.fst) .nil

theorem mem_retiredLists {J old base is g u} :
    u∈retiredLists J old base is g ↔ u∈base g ∨
    ∃i∈is, g=i.2 ∧ ∃e∈lostRay J old i, entryOf i.2 e=u := by
  induction is with
  | nil => simp [retiredLists]
  | cons i is ih =>
    simp only [retiredLists,prependLost,List.exists_mem_cons_iff]
    by_cases eq : g=i.2
    · subst g
      simp [lostEntries,ih,or_left_comm]
    · simp [eq,ih]

theorem retired_slots_exec (is : List Ray) (s : Mem) (dir : ℕ) (J : Inputs)
    (old now : Ray→Option RayRow) (base : Bool→List RetiredEntry)
    (table : Table s.heap dir now) (port : s.reg 38=.ptr dir) (saved : Backup s old)
    (nil_ : s.reg 5=.nil) (heads : residentLists s base) (nd : is.Nodup)
    (survives : ∀i,∀a∈old i,directed i.2 a∈J.eventSet ↔ ∃g, ∃e∈now (g,i.2),e.addr=a.addr)
    (resident : ∀i,∀e∈lostRay J old i,e.addr∈s.heap.keys)
    (disjoint : ∀i j,i≠j → ∀e∈lostRay J old i,∀a∈lostRay J old j,e.addr≠a.addr)
    (outside : ∀i,∀e∈lostRay J old i,∀g,e.addr∉(base g).map Prod.fst) :
    ∃t,(retiredSlots is).exec s=some t ∧ t.heap.keys=s.heap.keys ∧ residentLists t (retiredLists J old base is) ∧
      (∀j f,(∀i∈is,∀e∈lostRay J old i,j≠e.addr) ∨ f≠4 → read t.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[70,71,42,46] → t.reg k=s.reg k := by
  induction is with
  | nil => exact ⟨s,rfl,rfl,heads,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨notIn,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨v,exec,keys,lists,frame_,regs⟩ := ih rest
    let xs := retiredLists J old base is
    have tab : Table v.heap dir now := fun k => (frame_ _ _ (.inr (by
      rcases k with ⟨g,r⟩;cases g <;> cases r <;> decide))).trans (table k)
    have bak : Backup v old := fun k => (regs _ (by rcases k with ⟨g,r⟩;cases g <;> cases r <;> decide)).trans (saved k)
    have apart (e) (m : e∈lostRay J old i) (g) : e.addr∉(xs g).map Prod.fst := by
      intro h; obtain ⟨u,mu,eq⟩ := List.mem_map.mp h
      rcases mem_retiredLists.mp mu with orig | ⟨j,mj,_,a,ma,id_⟩
      · exact outside i e m g (List.mem_map.mpr ⟨u,orig,eq⟩)
      · exact disjoint i j (fun eq => notIn (eq ▸ mj)) e m a ma ((congrArg Prod.fst id_).trans eq).symm
    obtain ⟨t,one,k,head_,links,frame,keep⟩ := retire_slot v dir i J old now (xs i.2) tab
      ((regs _ (by decide)).trans port) bak ((regs _ (by decide)).trans nil_) (survives i)
      (fun a m => keys ▸ resident i a m) (fun a m => apart a m i.2) (lists i.2).1 (lists i.2).2
    refine ⟨t,by simp [retiredSlots,Script.exec,exec,one],k.trans keys,?_,?_,?_⟩
    · intro g
      by_cases same : g=i.2
      · subst g;simpa [retiredLists,prependLost,xs] using And.intro head_ links
      · have distinct : retirePort g≠retirePort i.2 := fun eq => same ((by decide : ∀ a b : Bool,retirePort a=retirePort b → a=b) g i.2 eq)
        have first_ := (keep (retirePort g) (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨(by cases g <;> decide), (by cases g <;> decide), distinct⟩)).trans (lists g).1
        have second_ := (lists g).2.copy (fun a ma => frame a 4 (.inl (fun e me eq => apart e me g (eq ▸ ma))))
        simpa [retiredLists,prependLost,same] using And.intro first_ second_
    · intro j f safe
      exact (frame j f (safe.imp_left (fun h => h i List.mem_cons_self))).trans
        (frame_ j f (safe.imp_left (fun h k mk => h k (.tail i mk))))
    · intro k safe;exact (keep _ (by have h := safe; simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h ⊢;exact ⟨h.1,h.2.1,by cases i.2;exact h.2.2.1;exact h.2.2.2⟩)).trans (regs _ safe)

end DCH.Merger.Physical.BridgeCode.RayScan
