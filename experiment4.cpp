#include <iostream>
#include <ctime>

using namespace std;
class Domain{
    string doctors[3];
    int size;
    public:
    Domain(string d[3], int s) {
        for (int i = 0; i < 3; i++) {
            doctors[i] = d[i];
        }
        size = s;
    } 

    string getDoctors() {
        string result = "";
        for (int i = 0; i < size; i++) {
            result += doctors[i];
            if (i < size - 1) {
                result += ", ";
            }
        }
        return result;
    }
   void remove(string name) {
        for (int i = 0; i < size; i++) {
            if (doctors[i] == name) {
                for (int j = i; j < size - 1; j++) {
                    doctors[j] = doctors[j + 1];
                }
                size--;
                break;
            }
        }
    }
    void addDoctor(string name) {//returns the doctor after the backtracking in the domain
         bool found = false;
        for (int i = 0; i < size; i++) {
        if(doctors[i]==name){
            found = true;
            break;}
        }
         if(size<3 && !found){
                doctors[size] = name;
                size++;
            }
        }
        
int getSize() {
    return size;
}

string getDoctor(int index) {
    return doctors[index];
}
        
};
class Variable{
    string name;
    Domain dom;
    string assignedDoctor;
    public:
    Variable(string n, Domain d) : name(n), dom(d) {
        assignedDoctor = "";
    }
   string getName(){
        return name;
    }
   Domain& getDomain(){
        return dom;
    }
    string getAssignedDoctor(){
        return assignedDoctor;
    }
    void assign(string doctor){
        assignedDoctor = doctor;        
    }
 
    void unassign(){
        assignedDoctor = "";
    }
    bool isAssigned(){
        return assignedDoctor != "";
    }
    void display(){
        cout << "Variable: " << name << endl;
        cout << "Domain: " << dom.getDoctors() << endl;
        cout << "Assigned Doctor: " << assignedDoctor << endl;
    }
        
};

class Constraint{
    Variable* va;
    int size;
    public:
    void setVariables(Variable* v, int s) {
        va = v;
        size = s;
    }
       
    
 bool checkRestPeriod() {
    if (va[1].isAssigned() && va[2].isAssigned()) {
        if (va[1].getAssignedDoctor() == va[2].getAssignedDoctor())
            return false;
    }

    if (va[3].isAssigned() && va[4].isAssigned()) {
        if (va[3].getAssignedDoctor() == va[4].getAssignedDoctor())
            return false;
    }

    return true;
}
 bool checkFairness(){
      bool worked[3]={false,false,false};
      string doctors[3] = { "Dr. Adams", "Dr. Baker","Dr. Clark"};
    for(int i=0;i<size;i++){
        if(va[i].isAssigned()){
            string assignedDoctor = va[i].getAssignedDoctor();
            for(int k=0;k<3;k++){
                if(assignedDoctor == doctors[k]){
                    worked[k] = true;
                    break;
                }
            }
        }
        }
        for(int k=0;k<3;k++){
            if(!worked[k]){
             cout << "Constraint violated:  " << doctors[k] << "  has not worked any shifts." << endl;

                return false;
            }
        }
        return true;
    }
    bool checkSpecialty() {
    if (!va[3].isAssigned())
        return true;
    return va[3].getAssignedDoctor() == "Dr. Adams";

}
bool checkextraConstraint() {
    if (va[0].isAssigned() && va[5].isAssigned()) {
        return (va[0].getAssignedDoctor() == va[5].getAssignedDoctor());
    }
    return true;

}
};
 class CSP{
    Variable* shifts;
    int totalVals;
    Constraint cons;
    public:
      CSP(Variable* s, int t)
    {
        shifts = s;
        totalVals = t;
        cons.setVariables(shifts, totalVals);
    }


    void initialize(){
        for(int i=0;i<totalVals;i++){//unassigns all the shifts 
            shifts[i].unassign();
        }
    }
    Variable& getShift(int index){//returns the shift at the given index
        return shifts[index];
    }

    
    int getTotalShifts(){
        return totalVals;
    }
    void displayShifts(){
        for(int i=0;i<totalVals;i++){
            shifts[i].display();
        }
    }
    bool checkPartialConsistency(){//checks if the constraints are satisfied for the assigned shifts(we use it while backtraking)
        return cons.checkRestPeriod() && cons.checkSpecialty()&& cons.checkextraConstraint();
    }

    //checks if the constraints are satisfied for all the shifts(we use it after assigning all the shifts)
    bool checkConstraints() {
    return cons.checkRestPeriod()
        && cons.checkFairness()
        && cons.checkSpecialty()&& cons.checkextraConstraint();
} 

void pruneNeighbor(int neighborIndex, string doctor,
                   string removed[6][3], int removedCount[6]) {

    Variable& neighbor = shifts[neighborIndex];

    // Do not modify an already assigned variable
    if (neighbor.isAssigned())
        return;

    Domain& domain = neighbor.getDomain();

    for (int i = 0; i < domain.getSize(); i++) {

        if (domain.getDoctor(i) == doctor) {

            removed[neighborIndex][removedCount[neighborIndex]] = doctor;
            removedCount[neighborIndex]++;

            domain.remove(doctor);
            break;
        }
    }
}

bool forwardCheck(int index, string doctor,
                  string removed[6][3], int removedCount[6]) {
   // Extra Constraint: X6 = X1

if (index == 0 || index == 5) {

    int neighborIndex = (index == 0) ? 5 : 0;

    Variable& neighbor = shifts[neighborIndex];

    if (!neighbor.isAssigned()) {

        Domain& domain = neighbor.getDomain();

        for (int i = 0; i < domain.getSize(); i++) {

            if (domain.getDoctor(i) != doctor) {

                removed[neighborIndex][removedCount[neighborIndex]] =
                    domain.getDoctor(i);

                removedCount[neighborIndex]++;

                domain.remove(domain.getDoctor(i));

                i--;
            }
        }
    }
}
    if (index == 1)
        pruneNeighbor(2, doctor, removed, removedCount);

    if (index == 2)
        pruneNeighbor(1, doctor, removed, removedCount);

    // Rest Period: Sat-Night and Sun-Day
    if (index == 3)
        pruneNeighbor(4, doctor, removed, removedCount);

    if (index == 4)
        pruneNeighbor(3, doctor, removed, removedCount);

    // Specialty: Sat-Night must be Dr. Adams
    if (!shifts[3].isAssigned()) {

        Domain& specialtyDomain = shifts[3].getDomain();

        for (int i = 0; i < specialtyDomain.getSize(); i++) {

            string name = specialtyDomain.getDoctor(i);

            if (name != "Dr. Adams") {

                removed[3][removedCount[3]] = name;
                removedCount[3]++;

                specialtyDomain.remove(name);
                i--;
            }
        }
    }

    // Check if any unassigned variable has an empty domain
    for (int i = 0; i < totalVals; i++) {

        if (!shifts[i].isAssigned() &&
            shifts[i].getDomain().getSize() == 0) {

            return false;
        }
    }

    return true;
}

void restoreDomains(string removed[6][3], int removedCount[6]) {

    for (int i = 0; i < totalVals; i++) {

        for (int j = 0; j < removedCount[i]; j++) {

            shifts[i].getDomain().addDoctor(removed[i][j]);
        }
    }
}
 };

     class Heuristic{//responsble of selecting the next variable to assign based on the minimum remaining values heuristic
        CSP& cps;

        public:
        Heuristic(CSP& c) : cps(c) {}

        Variable* selectVariable() {
            int minDomainSize = 4; // Since we have 3 doctors, the maximum domain size is 3
            Variable* selectedVariable = nullptr;

            for(int i = 0; i < cps.getTotalShifts(); i++){
                Variable& currentShift = cps.getShift(i);
                if(!currentShift.isAssigned()){
                    int domainSize = currentShift.getDomain().getSize();//get the size of the domain
                    if(domainSize < minDomainSize){
                        minDomainSize = domainSize;
                        selectedVariable = &currentShift;
                    }
                }
            }

            return selectedVariable;
        }


void displaySelectedVariable() {
    Variable* selectedVar = selectVariable();

    if (selectedVar != nullptr) {
        cout << "Selected Variable: "
             << selectedVar->getName() << endl;

        cout << "Domain: "
             << selectedVar->getDomain().getDoctors() << endl;
    }
}
    };


    
class backtracking {
    CSP& cps;
    Heuristic heuristic;

    int nodes;
    int backtracks;
    bool solutionFound;

public:
    backtracking(CSP& c)
        : cps(c), heuristic(c) {

        nodes = 0;
        backtracks = 0;
        solutionFound = false;
    }

   
void solve() {

    if (solutionFound)
        return;

    Variable* currentShift = heuristic.selectVariable();

    // All variables are assigned
    if (currentShift == nullptr) {

        if (cps.checkConstraints())
            solutionFound = true;

        return;
    }

    // Find the index of the selected variable
    int index = -1;

    for (int i = 0; i < cps.getTotalShifts(); i++) {

        if (&cps.getShift(i) == currentShift) {
            index = i;
            break;
        }
    }

    Domain& domain = currentShift->getDomain();

    for (int i = 0; i < domain.getSize(); i++) {

        string doctor = domain.getDoctor(i);

        currentShift->assign(doctor);
        nodes++;

        // Save removed domain values at this recursion level
        string removed[6][3];
        int removedCount[6] = {0, 0, 0, 0, 0, 0};

        if (cps.checkPartialConsistency() &&
            cps.forwardCheck(index, doctor, removed, removedCount)) {

            solve();
        }

        // Restore all values removed by Forward Checking
        cps.restoreDomains(removed, removedCount);

        if (solutionFound)
            return;

        currentShift->unassign();
        backtracks++;
    }
}
void solveNaive() {

    if (solutionFound)
        return;

    // Select the first unassigned variable in the original order
    Variable* currentShift = nullptr;

    for (int i = 0; i < cps.getTotalShifts(); i++) {
        if (!cps.getShift(i).isAssigned()) {
            currentShift = &cps.getShift(i);
            break;
        }
    }

    // All variables are assigned
    if (currentShift == nullptr) {
        if (cps.checkConstraints())
            solutionFound = true;

        return;
    }

    // Try every doctor in the current domain
    Domain& domain = currentShift->getDomain();

    for (int i = 0; i < domain.getSize(); i++) {

        string doctor = domain.getDoctor(i);

        currentShift->assign(doctor);
        nodes++;

        // Check constraints, but do not use Forward Checking
        if (cps.checkPartialConsistency()) {
            solveNaive();
        }

        if (solutionFound)
            return;

        currentShift->unassign();
        backtracks++;
    }
}
void resetSearch() {
    nodes = 0;
    backtracks = 0;
    solutionFound = false;
}
    int getNodes() {
        return nodes;
    }

    int getBacktracks() {
        return backtracks;
    }

    void displaySolution() {
        if (solutionFound) {
            cout << "Solution found:" << endl;
            cps.displayShifts();
        }
        else {
            cout << "No solution found." << endl;
        }
    }
};

int main() {

    string doctors[3] = {
    "Dr. Adams",
    "Dr. Baker",
    "Dr. Clark"
};

    Domain d(doctors, 3);

    Variable shifts[6] = {
        Variable("Fri-Day", d),
        Variable("Fri-Night", d),
        Variable("Sat-Day", d),
        Variable("Sat-Night", d),
        Variable("Sun-Day", d),
        Variable("Sun-Night", d)
    };

    CSP csp(shifts, 6);

    backtracking bt(csp);

     cout << "Naive Backtracking:" << endl;

    csp.initialize();
    bt.resetSearch();

    clock_t start1 = clock();

    bt.solveNaive();

    clock_t end1 = clock();

    double time1 = double(end1 - start1) / CLOCKS_PER_SEC;
    cout<<endl;

    bt.displaySolution();
      cout<<endl;
    cout << "Nodes: " << bt.getNodes() << endl;
    cout << "Backtracks: " << bt.getBacktracks() << endl;
    cout << "Time: " << time1 << " seconds" << endl;

      cout<<'\n'<<endl;
         cout << "MRV + Forward Checking:" << endl;

    csp.initialize();
    bt.resetSearch();

    clock_t start2 = clock();

    bt.solve();

    clock_t end2 = clock();

    double time2 = double(end2 - start2) / CLOCKS_PER_SEC;
    cout<<endl;

    bt.displaySolution();
    cout<<endl;

    cout << "Nodes:" << bt.getNodes() << endl;
    cout << "Backtracks: " << bt.getBacktracks() << endl;
    cout << "Time: " << time2 << " seconds" << endl;
    return 0;
}