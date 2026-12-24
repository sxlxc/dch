module

public import DCH.Merger.Machine.CreateGapImage
public import DCH.Merger.Machine.RetainedCall

/-! A retained source shell changes its client base. The pointer
machine keeps the shell address and its coordinates, so every bridge
descriptor in either permanent room remains valid on the rebased thread. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

theorem SeparatedArchive.room {I src h loc room} (a : SeparatedArchive I src h loc room) {d c} (m : c∈src d) : Room h loc room c.point := by
  cases a with
  | pair _ _ slots => exact (slots d c m).room rfl rfl
  | empty _ slots => exact (slots d c m).room rfl rfl

def rebaseData (old x : Cell) (r : Data) : Data :=
  ⟨Retained.change old x r.facing,Retained.change old x r.other,Retained.change old x r.contact⟩

theorem gap_rebase {I src e g out inc} (r : GapRows I src e g out inc) (old x : Cell) :
    GapRows I (fun d => (src d).map (Retained.change old x)) e g (rebaseData old x out) (rebaseData old x inc) := by
  have valid {S T p f} {z : Data} (v : z.Valid S T p f) : (rebaseData old x z).Valid S T p f := by
    obtain ⟨a,b,c⟩ := v
    exact ⟨by simpa [rebaseData] using a,by simpa [rebaseData] using b,by simpa [rebaseData] using c⟩
  exact ⟨(Retained.change_point ..).trans r.left,(Retained.change_point ..).trans r.right,valid r.outgoing,valid r.incoming,
    ⟨List.mem_map_of_mem r.outgoingCells.1,List.mem_map_of_mem r.outgoingCells.2.1,List.mem_map_of_mem r.outgoingCells.2.2⟩,
    ⟨List.mem_map_of_mem r.incomingCells.1,List.mem_map_of_mem r.incomingCells.2.1,List.mem_map_of_mem r.incomingCells.2.2⟩⟩

theorem retained_slots {h k : Storage} {a : ℕ} {rooms : Bool→ℕ} {raw : Bool→Option Data} (old x : Cell)
    (s : Slots h a rooms raw) (pub : ∀w,read h a 7=some w → read k a 7=some w)
    (keep : ∀f j w,read h (rooms f) j=some w → read k (rooms f) j=some w) :
    Slots k a rooms (fun f => (raw f).map (rebaseData old x)) := by
  refine ⟨pub _ s.first,keep _ _ _ s.second,fun f no => keep _ _ _ (s.empty f (by simpa using no)),?_⟩
  intro f z yes
  obtain ⟨r,prior,rfl⟩ := Option.map_eq_some_iff.mp yes
  have st := s.used f r prior
  exact ⟨by simpa [Data.atRow,rebaseData] using keep f 0 _ st.edit,by simpa [Data.atRow,rebaseData] using keep f 1 _ st.keep,
    by simpa [Data.atRow,rebaseData] using keep f 2 _ st.target⟩

theorem SeparatedArchive.rebase {I src h k loc room} (arc : SeparatedArchive I src h loc room) (old x : Cell)
    (pub : ∀d,∀v∈src d,∀w,read h (loc v.point) 7=some w → read k (loc v.point) 7=some w)
    (keep : ∀d,∀v∈src d,∀f j w,read h (room v.point f) j=some w → read k (room v.point f) j=some w) :
    SeparatedArchive I (fun d => (src d).map (Retained.change old x)) k loc room := by
  cases arc with
  | empty no stored =>
    apply SeparatedArchive.empty no
    intro d v m;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    simpa only [Retained.change_point,Option.map_none] using retained_slots old x (stored d c hc) (pub d c hc) (keep d c hc)
  | @pair e g out inc gp r stored =>
    apply SeparatedArchive.pair gp (gap_rebase r old x)
    intro d v m;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    have mapped (f : Bool) : (pairData e out inc c.point f).map (rebaseData old x)=
        pairData e (rebaseData old x out) (rebaseData old x inc) c.point f := by
      cases f <;> simp only [pairData,Bool.false_eq_true,ite_false,ite_true] <;> split <;> rfl
    rw [Retained.change_point,←funext mapped];exact retained_slots old x (stored d c hc) (pub d c hc) (keep d c hc)

end DCH.Merger.Physical.PaperReplace
