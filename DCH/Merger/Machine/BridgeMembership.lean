module

public import DCH.Merger.Machine.BridgeReport

/-! Read the two ownership marks directly from the stable handle to
choose its incoming mixed edge at creation, including shared inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation Alignment
open scoped Classical

def Membership (h : Storage) (I : Inputs) (loc : Point→ℕ) :=
  ∀ p∈I.visible,∀ d,∃ w,read h (loc p) (SharedHandle.side d)=some w ∧ (w≠.nil ↔ p∈I.side d)

theorem ready_members {m I dir l r A B es} (c : Creation.Ready m I dir l r A B es) : Membership m.heap I (locate es) := by
  intro p hp d
  obtain ⟨g,mem⟩ : ∃ g,p∈I.side g := by
    have h := Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hp))
    rcases h with left|right
    · exact ⟨false,List.mem_toFinset.mp left⟩
    · exact ⟨true,List.mem_toFinset.mp right⟩
  obtain ⟨q,hq,rfl⟩ := c.find mem
  obtain ⟨e,he,_,pt,where_⟩ := c.members hq
  obtain ⟨_,record⟩ := (c.refs e he).1
  refine ⟨_,where_ ▸ record.shell d,?_⟩
  cases owned : e.group.owners.atSide d with
  | none =>
    simp [ptr]
    intro other
    obtain ⟨z,hz,zz⟩ := c.find other
    obtain ⟨v,hv,oc,_,had⟩ := c.members hz
    have eq : e=v := List.inj_on_of_nodup_map c.handles he hv (by rw [←where_,←had,zz])
    rw [←eq,owned] at oc;contradiction
  | some z =>
    have inside : z∈if d then B else A := c.side d ▸ List.mem_filterMap.mpr ⟨e,he,owned⟩
    have shape : (if d then B else A).map Cell.point=I.side d := by cases d <;> first | exact c.left | exact c.right
    have mem := (record.rows d z owned).1.trans pt.symm ▸ List.mem_map_of_mem (f:=Cell.point) inside
    simpa [ptr] using shape ▸ mem

def mixed (I : Inputs) (prev : Option Point) (q : Point) : Option Point :=
  prev.bind (fun p => if p∈I.side (chooseSide I q) then none else some p)

theorem mixed_iff (I : Inputs) (prev : Option Point) (q p : Point) :
    mixed I prev q=some p ↔ prev=some p ∧ p∉I.side (chooseSide I q) := by
  cases prev <;> simp [mixed];grind

def partnerField (d : Bool) : Code := .seq (load 33 (SharedHandle.side d) 35)
  (.branch (.equal 35 5) (assign (.copy 33 35)) (assign (.clear 35)))

def lookupPartner : Code :=
  .branch (.equal 33 5) (assign (.clear 35)) (.seq (load 0 3 35) (.branch (.equal 35 5) (partnerField true) (partnerField false)))

theorem partnerField_exec {s : Mem} {I loc u p} (inc : Membership s.heap I loc) (member : u∈I.visible)
    (prev : s.reg 33=.ptr (loc u)) (nil_ : s.reg 5=.nil) (d : Bool) (kind : d=chooseSide I p) :
    (partnerField d).exec s=some (s.put 35 (Publish.encode loc (mixed I (some u) p))) := by
  obtain ⟨w,rd,show_⟩ := inc u member d
  have read := read_exec (d:=35) prev rd
  by_cases h : u∈I.side d
  · have ne := show_.mpr h
    simp [partnerField,Script.exec,read,Comparison.target,assign,Atom.exec,Assignment.eval,Store.put,nil_,ne,Publish.encode,mixed,←kind,h,Function.update_idem]
  · have eq : w=.nil := not_not.mp (fun no => h (show_.mp no))
    simp [partnerField,Script.exec,read,Comparison.target,assign,Atom.exec,Assignment.eval,Store.put,nil_,eq,Publish.encode,mixed,←kind,h,prev,Function.update_idem]

theorem lookupPartner_exec {s : Mem} {I loc p prev} (inc : Membership s.heap I loc) (member : p∈I.visible)
    (old : ∀ q∈prev,q∈I.visible) (cur : s.reg 0=.ptr (loc p)) (last_ : s.reg 33=Publish.encode loc prev) (nil_ : s.reg 5=.nil) :
    lookupPartner.exec s=some (s.put 35 (Publish.encode loc (mixed I prev p))) := by
  cases prev with
  | none => simp [lookupPartner,Script.exec,Comparison.target,last_,nil_,mixed,Publish.encode,assign,Atom.exec,Assignment.eval]
  | some a =>
    have pa : s.reg 33=.ptr (loc a) := last_
    obtain ⟨w,rd,ok⟩ := inc p member false
    have one := read_exec (d:=35) cur (show read s.heap (loc p) 3=some w from rd)
    let t := s.put 35 w
    have last' : t.reg 33=.ptr (loc a) := pa
    have either (d : Bool) (side_ : d=chooseSide I p) := partnerField_exec (s:=t) inc (old a rfl) last' nil_ d side_
    by_cases left : p∈I.left
    · have neq := ok.mpr left
      have finish := either false (by simp [chooseSide,left])
      simp [lookupPartner,Script.exec,Comparison.target,pa,nil_,one,t,Store.put,neq] at finish ⊢
      simpa [Function.update_idem] using finish
    · have no : w=.nil := not_not.mp (fun no => left (ok.mp no))
      have finish := either true (by simp [chooseSide,left])
      simp [lookupPartner,Script.exec,Comparison.target,pa,nil_,one,t,Store.put,no] at finish ⊢
      simpa [Function.update_idem] using finish

end DCH.Merger.Physical.BridgeCode
